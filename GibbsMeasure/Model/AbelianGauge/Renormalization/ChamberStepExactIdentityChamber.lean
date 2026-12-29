/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepExactIdentity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepFluctuationTheorem
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepDeterminantQuotient
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepPremises

/-!
# The exact identity of the step at the chamber data (`k ≥ 1`)

QED3.tex 31a47c5 eq:rgnl-exact-step (l.12702–12706) in the proof of thm:rgnl-current-step
(l.12752–12836), at the native chamber data: the determinant family `E^d = chamberDeterminantTerm`
and the logarithm family `E^♯ = chamberActivityLogarithm`. The two premises of the frame theorem
`exists_chargeCeiling_stepTransform_chamberInputDensity_eq_succ_of_blockTransform_of_det` are
discharged by the block transformation with its fluctuation factor (route item B7,
`exists_chargeCeiling_chamberStep_blockTransform_inputDensityAt_eq_smul_exp_mul_exp`) and by the
determinant quotient (route steps A6 and B4,
`exists_chargeCeiling_inv_det_mul_det_eq_inv_det_mul_exp_chamberStep`); the box frames and the
rate frame are merged in the print's order of choice (`M = L^j` large, then the charge ceiling).

* `eventually_stepTransform_chamberInputDensity_eq_succ_chamberStep`: the native instance at every
  rate `κ`.
* `exists_rate_eventually_stepTransform_chamberInputDensity_eq_succ`: the frozen typing `(EX∃)`
  (W/lanes/c9det/r7/ExIn.lean), its corollary at `κ = 7 decay₀ + 7`.

Nothing here is named after thm:rgnl-current-step: its "Moreover" sentence and its level-zero
sentence (l.12717–12741) are not typed here.

## References

* QED3.tex 31a47c5: l.10760–10875, l.11236–11268, l.12695–12836.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

section ExactIdentityChamber

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory ProbabilityTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

/-- **The exact identity of the step at the chamber data, `k ≥ 1`, at every rate: the native
instance** (QED3.tex 31a47c5 eq:rgnl-exact-step l.12702–12706).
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
of the print." With these,
in the print's order of choice (l.11236–11245: the rate `κ` of the window, then `M = L^j` large,
then the charge ceiling, l.6250–6252): for every level `k ≥ 1`, `K' ≥ 13`, box radius
`0 < p₀ ≤ q^{-ε/4}`, mass `μ_k = L^k m₀ ∈ (0, 1/L]`, real `ε^v`, `m` with `|m| ≤ q^{3/4-8ε}`,
external family `𝔓_k`, `𝓔 ∈ K_k^x(κ)` with `‖𝓔‖ ≤ q^{1/4-7ε}`, `A' ∈ Dom_{k+1}` and
`𝒞' ∈ 𝔛_{k+1}`, the outgoing activity
`𝓔⁺ = stepActivity … chamberDeterminantTerm … chamberActivityLogarithm … 𝓔` (with the pair-part
selector of `chamberContraction`) is even and
`T_k^x 𝓕_k^x[ε^v, m, 𝓔] = 𝓕_{k+1}^x[L³(ε^v + ε_v(𝓔) + δε⁰_k), L(m + m(𝓔)), 𝓔⁺]` with `𝔓_k` on
the left and `𝔓_{k+1} = chamberExternalStep … 𝔓_k` on the right. Proof: the frame theorem
`exists_chargeCeiling_stepTransform_chamberInputDensity_eq_succ_of_blockTransform_of_det` with
its premise `hF` discharged by route item B7
(`exists_chargeCeiling_chamberStep_blockTransform_inputDensityAt_eq_smul_exp_mul_exp`, at
`ε^v + ε_v(𝓔)` and the external scalar `Σ_X 𝔓_k(X, 𝒞'_L)`; its insertion
`L⁻¹ (1ᵀ H_k^c)ᵀ ⊗ (1ᵀ H̄_k^c)ᵀ` is the frame's `Ψ^c` by `Matrix.transpose_one` and
`Matrix.one_mul`) and its premise `hD` by
`exists_chargeCeiling_inv_det_mul_det_eq_inv_det_mul_exp_chamberStep` (the antiperiodic character
gives `e^{2 i q α_χ} = 1`); the box frames of the two through
`eventually_chamberInverse_conditions`, route item B7 at the rate `κ` along `M = L^j`; the charge
ceiling is the minimum of the three (`q ≤ L^{1/2} q`). -/
theorem eventually_stepTransform_chamberInputDensity_eq_succ_chamberStep {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L) {ε α : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∀ (κ : ℝ), 7 * decay₀ + 7 ≤ κ → κ ≤ L * (κ - 6 * decay₀ - 4) - 1 →
    ∀ᶠ M in Filter.map (L ^ ·) Filter.atTop, ∀ [NeZero M], ∃ ē₀ : ℝ, 0 < ē₀ ∧
    ∀ (q : ℝ), 0 < q → (L : ℝ) ^ (1 / 2 : ℝ) * q ≤ ē₀ →
    ∀ (k K' : ℕ) [NeZero K'], 1 ≤ k → 13 ≤ K' →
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
  intro κ hκ hκL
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
  obtain ⟨ē₃, hē₃, M₃, H3⟩ :=
    exists_chargeCeiling_stepTransform_chamberInputDensity_eq_succ_of_blockTransform_of_det hρ L hL
      hL38 hε hε' hα0 hα1 bE
  obtain ⟨ēD, hēD, MD, HD⟩ :=
    exists_chargeCeiling_inv_det_mul_det_eq_inv_det_mul_exp_chamberStep hρ hρ1 L hL hL38 hε hε'
      hα0 hα1 bE
  filter_upwards [eventually_chamberInverse_conditions hL hL5 (max M₃ MD),
    exists_chargeCeiling_chamberStep_blockTransform_inputDensityAt_eq_smul_exp_mul_exp hρ hρ1 L hL
      hL8 hε hε' hα0 hα1 bE κ hκ hκL] with M hM HT
  intro _
  obtain ⟨h9, hLM, hodd, h4, hM₀⟩ := hM
  obtain ⟨ēT, hēT, HT⟩ := @HT ‹_›
  refine ⟨min (min ē₃ ēD) ēT, lt_min (lt_min hē₃ hēD) hēT, fun q hq hqē k K' _ hk hK' p₀ _ hp₀
    μ m₀ hμ hμ0 hμ1 αχ hχ _ _ _ _ _ _ _ εv m 𝔓 𝓔 h𝓔K hn hm A' hA' C' hC' ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hq' : q ≤ min (min ē₃ ēD) ēT :=
    (le_mul_of_one_le_left hq.le (Real.one_le_rpow hL1 (by norm_num))).trans hqē
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos hL0 k
  have hm0 : 0 < m₀ := lt_of_mul_lt_mul_left (by rw [mul_zero, ← hμ]; exact hμ0) hLk.le
  have hμ1' : μ ≤ 1 := hμ1.trans ((div_le_one hL0).2 hL1)
  have hm1 : m₀ ≤ 1 / (L ^ k : ℕ) := by
    rw [Nat.cast_pow, le_div_iff₀ hLk, mul_comm, ← hμ]
    exact hμ1'
  have hχ2 : ∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1 := fun I ↦ by
    rw [hχ I]
    norm_num
  let inst : DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
    fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
  obtain ⟨B, hB⟩ : ∃ B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
      B =
        (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
        (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
        (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
        chamberSeamField (L ^ k * (L * (M * K'))) αχ
        := ⟨_, rfl⟩
  let Ψ : Finset (Fin 3 → ZMod (L * K')) →
      WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1 :=
    fun X ↦ ⟨ExteriorAlgebra.map (
        ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
        (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
        (chamberSitePhase L k q B))
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
        (chamberBlockPhase L k (M * K') q B))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
        (chamberBlockPhase L k (M * K') q B))
        (1 / (L : ℝ)))ᵀ
        (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
        (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
        (chamberSitePhase L k q B))ᵀ
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K')) fun e ↦
        (chamberBlockPhase L k (M * K') q B e)⁻¹)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K')) fun e ↦
        (chamberBlockPhase L k (M * K') q B e)⁻¹)
        (1 / (L : ℝ)))ᵀ)
        ∘ₗ
        pairMap (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K'))))
        chamberGamma ![6, 6 * √2, 6 * √2, 6]
        ρ (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
        (chamberSitePhase L k q B))
        (chamberPairQuotient L k (L ^ k * M) q α B))
        (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K'))))
        chamberGamma ![6, 6 * √2, 6 * √2, 6]
        ρ (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
        (chamberSitePhase L k q B))
        (chamberPairQuotient L k (L ^ k * M) q α (-B)))
        )
      (
        (fun X ζ ↦ chamberActivityLogarithm ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
        (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
        (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
        (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
        (connectedPolymers (L * K')) (connectedPolymers (L * K')) (m : ℂ)
        𝓔 X ζ)
        X
        (connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
          (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C'))),
      map_mem_even _ (chamberActivityLogarithm_mem_even _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _)⟩
  let VT : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
      Fin 2)) 1 :=
    ⟨
      chamberStepInteraction ρ μ L k (L * (M * K')) (L ^ k * M) rfl
      (fun x ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α αχ
      ((m : ℂ) + chamberMassExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔)
      (connectedPolymers (L * K'))
      (remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
      cubeIndex (L ^ k * M) (L * K') x.1)
      (fun a ↦ (toLex (Sum.inl a, 0) :
      ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
      (fun a ↦ toLex (Sum.inl a, 1)) (smallPolymers (L * K') L)
      (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K')) 0
      (extendFamily _ 𝓔))
      (connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
      (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C')).1
      (connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
      (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C')).2,
      chamberStepInteraction_mem_even _ _ _ _ _ _ _ _ _ _ _ _ _
        (fun X ζ ↦ mem_even_remainderFamily _ _ _ _ _ _ 0
          (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔K) X ζ) _ _⟩
  let u : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1 :=
    ⟨ExteriorAlgebra.map
        ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
        (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
        (chamberSitePhase L k q B))
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
        (chamberBlockPhase L k (M * K') q B))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
        (chamberBlockPhase L k (M * K') q B))
        (1 / (L : ℝ)))ᵀ
        (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
        (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
        (chamberSitePhase L k q B))ᵀ
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K')) fun e ↦
        (chamberBlockPhase L k (M * K') q B e)⁻¹)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K')) fun e ↦
        (chamberBlockPhase L k (M * K') q B e)⁻¹)
        (1 / (L : ℝ)))ᵀ)
        (
        chamberStepInteraction ρ μ L k (L * (M * K')) (L ^ k * M) rfl
        (fun x ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α αχ
        ((m : ℂ) + chamberMassExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔)
        (connectedPolymers (L * K'))
        (remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) :
        ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) (smallPolymers (L * K') L)
        (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K')) 0
        (extendFamily _ 𝓔))
        (connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
        (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C')).1
        (connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
        (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C')).2),
      map_mem_even _ (chamberStepInteraction_mem_even _ _ _ _ _ _ _ _ _ _ _ _ _
        (fun X ζ ↦ mem_even_remainderFamily _ _ _ _ _ _ 0
          (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔K) X ζ) _ _)⟩
  let V : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2)) 1 :=
    fun z ↦ ⟨
      chamberStepInteraction ρ μ L k (L * (M * K')) (L ^ k * M) rfl
      (fun x ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α αχ
      ((m : ℂ) + chamberMassExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔)
      (connectedPolymers (L * K'))
      (remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
      cubeIndex (L ^ k * M) (L * K') x.1)
      (fun a ↦ (toLex (Sum.inl a, 0) :
      ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
      (fun a ↦ toLex (Sum.inl a, 1)) (smallPolymers (L * K') L)
      (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K')) 0
      (extendFamily _ 𝓔))
      ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
      (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
      chamberPhotonField L k (L * (M * K')) rfl (chamberBlockFluctuation L (M * K') k bE z))
      (connectionScale L (L ^ k) (M * K') (C', 0)).1,
      chamberStepInteraction_mem_even _ _ _ _ _ _ _ _ _ _ _ _ _
        (fun X ζ ↦ mem_even_remainderFamily _ _ _ _ _ _ 0
          (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔K) X ζ) _ _⟩
  have key := H3 q hq ((hq'.trans (min_le_left _ _)).trans (min_le_left _ _)) μ M k K' hk h9 hK'
    hLM hodd h4 ((le_max_left _ _).trans hM₀) hμ0.le hμ1' κ αχ hχ (εv : ℂ) (m : ℂ) 𝔓 𝓔 h𝓔K p₀
    hp₀ A' hA' C' hC' (fun S ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
    (chamberDeterminantTerm ρ L M K' k m₀ q αχ)
    (fun X ζ ↦ chamberActivityLogarithm ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
    (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
    (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
    (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
    (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
    (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
    (connectedPolymers (L * K')) (connectedPolymers (L * K')) (m : ℂ)
    𝓔 X ζ)
    B hB Ψ u V (fun _ _ ↦ rfl) rfl (fun _ ↦ rfl)
  refine ⟨fun Y ζ ↦ mem_even_stepActivity _ _ _ _ (fun T hT ↦ by rw [hT.1]; exact even_two) _ _ _
    _ _ _ _ _ _ (fun X ζ ↦ chamberActivityLogarithm_mem_even _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _) (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔K) Y ζ,
    key ?_ (HD q hq ((hq'.trans (min_le_left _ _)).trans (min_le_right _ _)) M k K' hk h9 hK'
      hLM hodd h4 ((le_max_right _ _).trans hM₀) A' hA' C' hC' μ m₀ hμ hμ0.le hμ1' αχ hχ2) _⟩
  exact HT q hq (hq'.trans (min_le_right _ _)) m₀ p₀ hK' hk hm0.le hm1 hp₀ αχ (m : ℂ) 𝓔 h𝓔K
    (hn.trans (ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left (Real.rpow_pos_of_pos hq _).le (by norm_num))))
    (by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hm.trans (le_mul_of_one_le_left (Real.rpow_pos_of_pos hq _).le (by norm_num)))
    A' hA' C' hC' _ rfl μ hμ B hB _ (fun _ ↦ rfl)
    ((εv : ℂ) + chamberVacuumExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔)
    (∑ X ∈ connectedPolymers (L * K'), 𝔓 X (connectionScale L (L ^ k) (M * K') (C', 0)).1)
    ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
    (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
    (chamberSitePhase L k q B))
    (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
    (chamberBlockPhase L k (M * K') q B))
    (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
    (chamberBlockPhase L k (M * K') q B))
    (1 / (L : ℝ)))ᵀ
    (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
    (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
    (chamberSitePhase L k q B))ᵀ
    (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K')) fun e ↦
    (chamberBlockPhase L k (M * K') q B e)⁻¹)
    (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K')) fun e ↦
    (chamberBlockPhase L k (M * K') q B e)⁻¹)
    (1 / (L : ℝ)))ᵀ)
    (by
      subst hB
      rw [Matrix.transpose_one, Matrix.one_mul, Matrix.one_mul])
    V (fun z _ ↦ by
      rw [connectionScale_chamberPhotonField_fst L k (M * K') _ _ A' C']
      try rfl)
    VT rfl u rfl Ψ (fun _ _ ↦ rfl)

/-- **The exact identity of the step at `k ≥ 1`, the frozen typing `(EX∃)`** (W/lanes/c9det/r7/
ExIn.lean, the variant with `∃ κ`; QED3.tex 31a47c5 eq:rgnl-exact-step l.12702–12706). Weaker
than the print, first: as `eventually_stepTransform_chamberInputDensity_eq_succ_chamberStep`
(`k ≥ 1`; the further ceiling of route step B3 at the source data, a READING of l.9540–9545;
`w_W = 1`; the antiperiodic character only). The rate is `κ = 7 decay₀ + 7`; the hypotheses of the
frozen typing that the proof does not use (the reflection eigenbasis, `q < 1`, the explicit charge
conditions, `K'` odd with `K' = L K''`, the volume condition, the reality of `𝓔`, `ρ < 1`) are
kept as typed; the source-order `∀ κ` form is the native instance at the given rate. -/
theorem exists_rate_eventually_stepTransform_chamberInputDensity_eq_succ :
    ∀ (ρ : ℝ), 0 < ρ → ρ < 1 →
    ∀ (L : ℕ) [NeZero L], Odd L → 4 ^ 8 ≤ L → (2400 : ℝ) ≤ (L : ℝ) ^ (1 / 8 - 3 / 400 : ℝ) →
    ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
    ∀ (α : ℝ), 1 - ε < α → α < 1 →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
    ∃ (κ : ℝ), 7 * decay₀ + 7 ≤ κ ∧ κ ≤ L * (κ - 6 * decay₀ - 4) - 1 ∧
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
  intro ρ hρ hρ1 L _ hL hL8 _ ε hε hε' α hα hα1 κb _ bE _
  have hd : 0 ≤ decay₀ := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hL' : (65536 : ℝ) ≤ L := by
    have h : 65536 ≤ L := by
      norm_num at hL8
      exact hL8
    exact_mod_cast h
  have hκ : 7 * decay₀ + 7 ≤ (L : ℝ) * (7 * decay₀ + 7 - 6 * decay₀ - 4) - 1 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (L : ℝ) - 7 by linarith) hd]
  refine ⟨7 * decay₀ + 7, le_rfl, hκ, ?_⟩
  filter_upwards [eventually_stepTransform_chamberInputDensity_eq_succ_chamberStep hρ hρ1.le L hL
    hL8 hε hε' (by linarith) hα1 bE (7 * decay₀ + 7) le_rfl hκ] with M hM
  intro _
  obtain ⟨ē₀, hē₀, H⟩ := @hM ‹_›
  exact ⟨ē₀, hē₀, fun q hq hqē _ _ _ k K' _ _ hk _ hK' _ _ _ _ p₀ _ hp₀ μ m₀ hμ hμ0 hμ1 αχ hχ
    _ _ _ _ _ _ _ εv m 𝔓 𝓔 h𝓔K _ hn hm A' hA' C' hC' ↦ H q hq hqē k K' hk hK' p₀ hp₀ μ m₀ hμ hμ0
    hμ1 αχ hχ εv m 𝔓 𝓔 h𝓔K hn hm A' hA' C' hC'⟩

end ExactIdentityChamber

end AbelianGauge
