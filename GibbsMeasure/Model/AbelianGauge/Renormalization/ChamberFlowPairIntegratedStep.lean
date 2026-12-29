/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepIntegratedIdentity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowLevelData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepPhotonDomain

/-!
# The integrated step at the data of the pair trajectory

QED3.tex 31a47c5 thm:term-density, proof l.14174-14186: "Let `y_j^x(A; a^{[j]})` be the integrated
density at level `j` along this trajectory. The exact integrated step gives
`y_{j+1}^x(A'; a^{[j+1]}) = ∫_{Box_j} dμ_I(ζ_j) y_j^x(A_j^min(A') + Sq_j ζ_j; a^{[j]})`"
(eq:rgnl-integrated-step, l.12709-12715). On the carrier the integrated step is
`eventually_chamberTerminalDensity_succ_eq_setIntegral` (the frozen typing `(IN)`); its activity
is a pair activity on `R̃_k × 𝔛_k` with three hypotheses (membership in `K_k^{x,ℂ}`, reality, the
ball). This file moves those three hypotheses onto the real pair space `K_k^x`, in which the
activities of the trajectory live, and states `(IN)` at the data of the trajectory.

* `chamberRealActivitySpace.val_mem_chamberActivitySpace`,
  `chamberRealActivitySpace.isRealFamily_extendFamily`: the family of a member of `K_k^x` lies in
  `K_k^{x,ℂ}` and is real (the two clauses of the carrier of `chamberRealActivitySpace`).
* `fact_legWeight_reconstructionRowConstant_pos`, `fact_sumElim_one_legWeight_pos`: the two
  positivity instances of `(IN)` at `w₃ = C_T q^{-1/4}/4`.
* `exists_chargeCeiling_integratedStep_conditions`: the charge conditions of `(IN)` and the box
  radius `(-log q)^p ≤ q^{-ε/4}` below one charge ceiling.
* `eventually_chamberTerminalDensity_succ_eq_setIntegral_of_mem_chamberRealActivitySpace`: `(IN)`
  for every member of `K_k^x` in the ball `‖E‖ ≤ q^{1/4-7ε}`.
* `exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_chamberFlowPairActivity`: `(IN)`
  at the levels `1 ≤ j + 1`, `j + 2 ≤ k_*` of the trajectory, at its activity `𝓔_{j+1}`, its mass
  `μ_{j+1}`, its charge `e_{j+1}`, its sides `L^m K'_{j+1}` and its box radius
  `v̂_{K-(j+1)}^{p₀}`, at the zero external connection, with every hypothesis on these data
  discharged.

## References

* QED3.tex (31a47c5): eq:rgnl-integrated-step (l.12709-12715), prop:rgfl-scales (l.13403-13431),
  prop:rgfl-continuation (l.13602-13634), thm:term-density (l.14140-14198).
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

section Link

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero M] [NeZero K]
  [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))] {e ε α κ R₀ : ℝ}

omit [NeZero M] [NeZero K] in
/-- **The family of a member of `K_k^x` lies in `K_k^{x,ℂ}`** (QED3.tex 31a47c5 l.8665-8668: the
real pair space is the reality condition on `K_k^{x,ℂ}`): the second clause of the carrier of
`chamberRealActivitySpace`. -/
theorem chamberRealActivitySpace.val_mem_chamberActivitySpace
    (E : chamberRealActivitySpace n N M K e ε α κ R₀) :
    E.1.1 ∈ chamberActivitySpace n N M K e ε α κ R₀ :=
  (mem_chamberRealActivitySpace.1 E.2).2

omit [NeZero M] [NeZero K] in
/-- **The family of a member of `K_k^x` is real** (QED3.tex 31a47c5 l.8665-8668, the reality map
`𝐊 𝓔(X; -ζ̄) = 𝓔(X; ζ)`): the first clause of the carrier of `chamberRealActivitySpace`, in the
form of the hypothesis of the integrated step (the family extended by zero off `R̃_k × 𝔛_k`). -/
theorem chamberRealActivitySpace.isRealFamily_extendFamily
    (E : chamberRealActivitySpace n N M K e ε α κ R₀) :
    IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
      (connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) (extendFamily _ E.1.1) :=
  (mem_chamberRealActivitySpace.1 E.2).1

end Link

/-- **The generator weights of the first localization at `w₃ = C_T q^{-1/4}/4` are positive** (the
first positivity instance of `eventually_chamberTerminalDensity_succ_eq_setIntegral`): for `L > 1`
and `q > 0`, `C_T = reconstructionRowConstant L (1 - L⁻¹) > 0`, and `h = q^{-1/4}/4`,
`q^{-1/4+ε}/4` are positive. -/
theorem fact_legWeight_reconstructionRowConstant_pos {N sc : ℕ} {s B₁ : Type*} {L : ℕ}
    (hL : 1 < L) {q : ℝ} (hq : 0 < q) (ε : ℝ) :
    Fact (∀ j : FirstLeg N sc s B₁ ×ₗ Fin 2, 0 < legWeight (N := N) (sc := sc) (s := s) (B₁ := B₁)
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 + ε) / 4) j) := by
  have hb : (0 : ℝ) < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hL))
  exact ⟨fun j ↦ legWeight_pos (div_pos (mul_pos (reconstructionRowConstant_pos L hb)
    (Real.rpow_pos_of_pos hq _)) four_pos) (div_pos (Real.rpow_pos_of_pos hq _) four_pos)
    (div_pos (Real.rpow_pos_of_pos hq _) four_pos) j⟩

/-- **The weights of the step pairing are positive** (the second positivity instance of
`eventually_chamberTerminalDensity_succ_eq_setIntegral`): weight `1` on the chamber generators and
the generator weights of the first localization at `w₃ = C_T q^{-1/4}/4`. -/
theorem fact_sumElim_one_legWeight_pos {N sc : ℕ} {s B₁ : Type*} {L : ℕ} (hL : 1 < L) {q : ℝ}
    (hq : 0 < q) (ε : ℝ) :
    Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := N) (sc := sc) (s := s) (B₁ := B₁)
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 + ε) / 4)) (ofLex g : ((B₁ × s) ×ₗ Fin 2) ⊕ _)) := by
  have h := (fact_legWeight_reconstructionRowConstant_pos (N := N) (sc := sc) (s := s)
    (B₁ := B₁) hL hq ε).out
  exact ⟨fun g ↦ by
    rcases ofLex g with _ | b
    · exact one_pos
    · exact h b⟩

/-- **The charge conditions of the integrated step below one charge ceiling** (QED3.tex 31a47c5
eq:photon-domain-small-charge l.6241-6252 and the charge part of l.11240-11268, in the form of
`eventually_chamberTerminalDensity_succ_eq_setIntegral`): for `0 < ε ≤ 1/200` and every exponent
`p` there is `ē > 0` such that every `0 < q ≤ ē` has `q < 1`, `q^ε ≤ 1/4`, `q^{1/4} + q^ε ≤ 1`,
`4 q^{1/4+2ε} + 2 q^{3ε} ≤ 1`, `8 q^{3/4-7ε/2} ≤ 1` and the box radius `(-log q)^p ≤ q^{-ε/4}`
(l.6243 at `p_{0,k} = (-log e_k)^{p₀}`, l.6237-6238). -/
theorem exists_chargeCeiling_integratedStep_conditions {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200)
    (p : ℝ) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ q : ℝ, 0 < q → q ≤ ē → q < 1 ∧
      (q ^ ε ≤ 1 / 4 ∧ q ^ (1 / 4 : ℝ) + q ^ ε ≤ 1 ∧
        4 * q ^ (1 / 4 + 2 * ε) + 2 * q ^ (3 * ε) ≤ 1) ∧
      8 * q ^ (3 / 4 - 7 * ε / 2) ≤ 1 ∧ (-Real.log q) ^ p ≤ q ^ (-ε / 4) := by
  refine exists_pos_forall_le_of_eventually_nhdsGT ?_
  filter_upwards [eventually_mul_rpow_le 1 (by norm_num : (0 : ℝ) < 1 / 2) one_pos,
    eventually_mul_rpow_le 1 (by norm_num : (0 : ℝ) < 1 / 4) hε,
    eventually_mul_rpow_le 1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_mul_rpow_le 4 (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : (0 : ℝ) < 1 / 4 + 2 * ε),
    eventually_mul_rpow_le 2 (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (0 : ℝ) < 3 * ε),
    eventually_mul_rpow_le 8 one_pos (by linarith : (0 : ℝ) < 3 / 4 - 7 * ε / 2),
    eventually_neg_log_rpow_le_rpow p hε, self_mem_nhdsWithin] with q h1 h2 h3 h4 h5 h6 h7 hq
  have hq0 : (0 : ℝ) < q := hq
  rw [Real.rpow_one, one_mul] at h1
  rw [one_mul] at h2 h3
  exact ⟨by linarith, ⟨h2, by linarith, by linarith⟩, h6, h7⟩

/-- **The integrated step for every real pair activity in the ball** (QED3.tex 31a47c5
eq:rgnl-integrated-step l.12709-12715, `y_{k+1}^x(A'; 𝒞') = ∫_{Box_k} dμ_I(ζ)
y_k^x(A_k^min(A') + Sq_k ζ; 𝒞'_L)`, with the activity a member of the real pair space `K_k^x`,
l.8665-8668, of norm at most `q^{1/4-7ε}`, l.11236-11268): the frozen typing
`eventually_chamberTerminalDensity_succ_eq_setIntegral`, in the same frame and binder order, with
its three hypotheses on the activity (membership in `K_k^{x,ℂ}`, reality, the activity ball)
discharged for `𝓔 = E` by `chamberRealActivitySpace.val_mem_chamberActivitySpace`,
`chamberRealActivitySpace.isRealFamily_extendFamily` and
`chamberRealActivitySpace.activityNorm_le_ofReal_of_norm_le`. WEAKER than the print, said first:
the frame of the frozen typing (`k ≥ 1`; the cube threshold `M = L^j` eventually and the charge
ceiling existential; the carrier's determinant family and weight `w_W = 1`); the hypotheses on
`L`, `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)`, beside the print's odd `L ≥ 13` (l.13358): they
follow from the print's condition `c_fl L^{−3/8+6/200} ≤ 1/16` (l.13377)
(`four_pow_le_and_le_rpow_of_flowParameter`); `1 - ε < α` beside l.20874,
l.20879, l.13374: not decided against the print. GENERALISATION: every member of `K_k^x` in the
ball. -/
theorem eventually_chamberTerminalDensity_succ_eq_setIntegral_of_mem_chamberRealActivitySpace :
    ∀ (ρ : ℝ), 0 < ρ → ρ < 1 →
    ∀ (L : ℕ) [NeZero L], Odd L → 4 ^ 8 ≤ L → (2400 : ℝ) ≤ (L : ℝ) ^ (1 / 8 - 3 / 400 : ℝ) →
    ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
    ∀ (α : ℝ), 1 - ε < α → α < 1 →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
    ∀ (κ : ℝ), 7 * decay₀ + 7 ≤ κ → κ ≤ L * (κ - 6 * decay₀ - 4) - 1 →
    ∀ᶠ M in Filter.map (L ^ ·) Filter.atTop, ∀ [NeZero M], ∃ ē₀ : ℝ, 0 < ē₀ ∧
    ∀ (q : ℝ) (hq : 0 < q), (L : ℝ) ^ (1 / 2 : ℝ) * q ≤ ē₀ →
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
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ),
    haveI : Fact (∀ g : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos hq
    ∀ E : chamberRealActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κ ((L : ℝ) * M),
      ‖E‖ ≤ q ^ (1 / 4 - 7 * ε) →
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
            E.1.1 X ζ) (extendFamily _ E.1.1) Y ζ ∈
          CliffordAlgebra.even (0 : QuadraticForm ℂ _),
      chamberTerminalDensity ρ (L * μk) L (k + 1) (M * K') (L * L ^ k * M)
          (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring)
          (fun x ↦ cubeIndex (L * L ^ k * M) K' x.1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) α
          ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)
          ((L : ℂ) ^ 3 * ((εv : ℂ) +
            chamberVacuumExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
              E.1.1 +
            (sliceBoxEnergy (Fin 3) L κb (M * K') p₀ : ℂ)))
          ((L : ℂ) * ((m : ℂ) +
            chamberMassExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
              E.1.1))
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
              E.1.1 X ζ) (extendFamily _ E.1.1))
          h𝓔p A' C' =
        ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀,
          chamberTerminalDensity ρ μk L k (L * (M * K')) (L ^ k * M) rfl
            (fun x ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α αχ (εv : ℂ) (m : ℂ)
            (connectedPolymers (L * K')) 𝔓 (extendFamily _ E.1.1)
            (extendFamily_mem_even_of_mem_chamberActivitySpace
                (chamberRealActivitySpace.val_mem_chamberActivitySpace E))
            (chamberBlockField L (M * K') k bE A' ζ)
            (connectionScale L (L ^ k) (M * K') (C', 0)).1
          ∂(Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
            gaussianReal 0 1) := by
  intro ρ hρ hρ1 L _ hL hL8 hL2400 ε hε hε' α hα hα1 κb _ bE hbE κ hκ hκL
  filter_upwards [eventually_chamberTerminalDensity_succ_eq_setIntegral ρ hρ hρ1 L hL hL8 hL2400 ε
    hε hε' α hα hα1 bE hbE κ hκ hκL] with M H
  intro _
  refine (@H ‹_›).elim fun ē₀ hH ↦ ⟨ē₀, hH.1, fun q hq hqē hq1 hc1 hc2 k K' K'' _ hk hK'o hK'
    hK''o hK'' hKK hlog p₀ _ hp₀ μk m₀ hμ hμ0 hμ1 αχ hχ _ _ _ _ _ _ _ εv m 𝔓 E hE hm A' hA' C'
    hC' ↦ ?_⟩
  have := fact_activityLegWeight_pos (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
    (s := Fin 2 ⊕ Fin 2) (ε := ε) hq
  exact hH.2 q hq hqē hq1 hc1 hc2 k K' K'' hk hK'o hK' hK''o hK'' hKK hlog p₀ hp₀ μk m₀ hμ hμ0
    hμ1 αχ hχ εv m 𝔓 E.1.1 (chamberRealActivitySpace.val_mem_chamberActivitySpace E)
    (chamberRealActivitySpace.isRealFamily_extendFamily E)
    (chamberRealActivitySpace.activityNorm_le_ofReal_of_norm_le hq E hE) hm A' hA' C' hC'

/-- **The integrated step at the data of the pair trajectory** (QED3.tex 31a47c5 thm:term-density,
proof l.14174-14181, "the exact integrated step gives `y_{j+1}^x(A'; a^{[j+1]}) = ∫_{Box_j}
dμ_I(ζ_j) y_j^x(A_j^min(A') + Sq_j ζ_j; a^{[j]})`", eq:rgnl-integrated-step l.12709-12715, along the
trajectory of prop:rgfl-continuation l.13602-13634): at every level `k = j + 1 ≥ 1` with
`j + 2 ≤ k_*`, the frozen typing `eventually_chamberTerminalDensity_succ_eq_setIntegral` holds at
the cube side `M = L^m`, the sides `K' = K'_{j+1}`, `K'' = K'_{j+2}`, the charge `q = e_{j+1}`, the
box radius `p₀ = v̂_{K-(j+1)}^{p₀}`, the decay rate `κ_d`, the zero external connection `C' = 0`,
the activity `𝓔 = 𝓔_{j+1}` of the pair trajectory along the mass sequence `μ` and its mass
`m = μ_{j+1}`. DISCHARGED from the trajectory: the cube threshold (`M = L^m` for large `m`), the
charge ceiling and the charge conditions (`e_{j+1} ≤ e_{j+2} ≤ e_{k_*}`), `K'_{j+1}`, `K'_{j+2}` odd
and at least `13` with `K'_{j+1} = L K'_{j+2}`, the volume `(log e_{j+1})² ≤ L K'_{j+1}`, the box
radius `p₀ ≤ e_{j+1}^{-ε/4}`, the activity hypotheses (`𝓔_{j+1} ∈ K_{j+1}^x`, so in
`K_{j+1}^{x,ℂ}` and real; `‖𝓔_{j+1}‖ ≤ e_{j+1}^{1/4-7ε}` by
`exists_chargeCeiling_norm_chamberFlowPairActivity_le_of_rate`), the mass bound (the window),
`0 ∈ 𝔛_{j+2}`, the two positivity instances. WEAKER than the print, said first: the free data of
the step stay binders with the hypotheses of the frozen typing: the reference mass `μ_k = L^k m₀`,
`0 < μ_k ≤ 1/L`, the character `α_χ` with `e^{i q α_χ} = -1`, the vacuum `ε^v` and the external
scalar family `𝔓` (the trajectory's vacuum and `𝔓_k` of l.13613-13614 are not defined on the
carrier), and the background `A' ∈ Dom_{j+2}`; the mass sequence is GIVEN in the window (the
produced masses `m_{j+1} = L(m_j + m(E_j))` of l.13528 are not defined on the carrier); the
existential frame (for each rate `κ_d` and each `ε` an existential threshold on the exponent `m`,
for each `p₀` one charge ceiling `ē` asked of `e_{k_*}`); the hypotheses of prop:rgfl-scales
(l.13403-13431), `v_K ≥ 1`, `r ≥ 2`, `m̄ > 0`. HYPOTHESES ON `L`, named: `4 ^ 8 ≤ L` and
`2400 ≤ L ^ (1/8 - 3/400)`, beside the print's odd `L ≥ 13` (l.13358) with
`c_fl L^{-3/8+6/200} ≤ 1/16` and `L^{-5/8} ≤ 1/4` (l.13377-13378): they follow from the third
(`four_pow_le_and_le_rpow_of_flowParameter`). `1 - ε < α`, beside `1 - ε̄ < α < 1` with `ε̄ = 1/200`
(l.20874, l.20879) and `0 < ε ≤ 1/200` (l.13374): not decided against the print.

ORDER OF THE BINDERS: the fixed parameters (`ρ < 1`, `L`, `α`, `bE`, the generator orders); the
rate `κ_d`, then `ε`; the threshold on `m` (eventually); `p₀`; the ceiling `ē`; the data
`r, T, K, v_K, m̄` and their hypotheses; the mass sequence `μ`; the level `j`; the free step data
`μ_k, m₀, α_χ, ε^v, 𝔓`; the background `A'`. -/
theorem exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_chamberFlowPairActivity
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
          h𝓔p A' 0 =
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
            (connectionScale L (L ^ (j + 1)) ((L ^ m) * (chamberFlowSide L m T K (j + 1))) (0, 0)).1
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
    (eventually_chamberTerminalDensity_succ_eq_setIntegral_of_mem_chamberRealActivitySpace ρ hρ
      hρ1 L hL hL8 hL2400 ε hε hεbar α hα hα1 bE hbE κd hκd1 hκd2)
  filter_upwards [HGm, exists_chargeCeiling_norm_chamberFlowPairActivity_le_of_rate hρ hρ1.le L
    hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m HG HN
  intro p0
  have hLm : NeZero (L ^ m) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  refine (@HG hLm).elim fun ē₀ hG ↦ (HN p0).elim fun ēN hN ↦
    (exists_chargeCeiling_integratedStep_conditions hε hεbar p0).elim fun ēc hc ↦
    ⟨min ē₀ (min ēN ēc), lt_min hG.1 (lt_min hN.1 hc.1), fun r T K vK mbar hvK hr hscale h31 hT
      hK hmbar hstop μ hμ j hj μk m₀ hμk hμk0 hμk1 αχ hχ εv 𝔓 A' hA' ↦ ?_⟩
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
    (hstop.trans ((min_le_right _ _).trans (min_le_left _ _))) μ hμ (j + 1) (by omega)
  have hfi := chamberFlowSpace.fact_weight_pos L m T K vK ε j
  have hnorm := (chamberFlowPairSpace.norm_succ_eq L m T K vK ε α κd j
    (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1))).symm.trans_le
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
  have hL0 : (0 : ℝ) < (L : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  exact hG.2 (Real.exp (-depthLogCharge L vK (K - (j + 1)))) hq
    (hsucc.trans_le (hle2.trans (min_le_left _ _))) hc'.1 hc'.2.1 ⟨hc'.2.2.1, hL38⟩ (j + 1)
    (chamberFlowSide L m T K (j + 1)) (chamberFlowSide L m T K (j + 1 + 1)) (by omega) hK1.1 hK1.2
    hK2.1 hK2.2 hKK hvol (depthLogCharge L vK (K - (j + 1)) ^ p0) hp0 μk m₀ hμk hμk0 hμk1 αχ hχ εv
    (μ (j + 1)) 𝔓 (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)) hnorm
    (hμ (j + 1) (by omega)) A' hA' 0 (zero_mem_differenceDomain_chamber (mul_pos hL0 hq))

end AbelianGauge
