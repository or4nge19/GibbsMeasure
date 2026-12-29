/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairNativeStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityFlowInstance
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairDefinedTo

/-!
# The exact step between two native densities of the pair trajectory, at the density level

QED3.tex 31a47c5 eq:rgnl-exact-step (l.12702–12706), `𝐓_k^x 𝓕_k^x[ε^v, m, 𝓔] =
𝓕_{k+1}^x[ε^{v,+}, m⁺, 𝓔⁺]`, along the trajectory of thm:term-density (proof l.14173–14186), and
QED3_supplement.tex l.4968–4983 (Step 1 of the proof of Proposition 6.3: `𝓕_k = 𝐓_{k-1} ⋯ 𝐓_0 𝓕_0`
on `Dom_k`). The carrier states the step between the native densities of two consecutive levels
for their Berezin integrals (`exists_chargeCeiling_chamberTerminalDensity_flowPairNative_succ_eq_
setIntegral`); this file states it for the densities themselves, as elements of the even algebra.

The native density of a level is read at a coarse side `S` given by an equation: the same input
density with the coarse side `S` and the presentation `T = L^k S` of its fine torus as a proof.
The fine torus, the activity, the cube map, the polymers and the external family stay those of
the level; only the coarse side, which is the type of the values, is `S`.

* `AbelianGauge.chamberInputDensity_castSide`: across equal torus data of the activity space, the
  input density at a fixed coarse side does not see the move of the activity by
  `chamberRealActivitySpace.castSide` (the density twin of `chamberTerminalDensity_castSide`,
  with the coarse side kept).
* `eventually_stepTransform_chamberInputDensity_eq_succ_of_mem_realSpace`:
  the exact step for every member of `K_k^x` in the ball.
* `exists_chargeCeiling_stepTransform_chamberInputDensity_eq_succ_flowPairActivity`:
  the exact step at the data of the pair trajectory.
* `exists_chargeCeiling_chamberInputDensity_stepActivity_eq_flowPairActivity_of_rate`:
  the output density of the step is the native density of the next level read at the output side.
* `AbelianGauge.exists_chargeCeiling_chamberInputDensity_flowPairNative_succ_eq_stepTransform`:
  the native density of level `j + 2` read at a side `S` is the block transformation of the native
  density of level `j + 1` read at `L S`.
* the `_of_le` forms of the last three: the window asked below a level `n ≤ k_*` only (the print's
  `|m_j| ≤ w_j` for `j < k`, QED3_supplement.tex l.4977).

## References

* QED3.tex (31a47c5): eq:rgnl-exact-step (l.12702–12706), l.13421, l.13527–13540,
  l.13612–13613, thm:term-density (proof l.14173–14186).
* QED3_supplement.tex: Proposition 6.3, proof, Step 1 (l.4968–4983).
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **The input density at a fixed coarse side does not see the move of the activity across equal
torus data** (QED3.tex 31a47c5 l.13420–13421: the output torus of a step is the torus of the next
level, identified without a map; the input density, eq:rg-step-input-density l.10650–10658, sees
the activity only through its values): for `(n, N, K, e) = (n', N', K', e')`, every coarse side
`S` with `n N = L^k S` and `n' N' = L^k S`, the density on `S` at the activity
`chamberRealActivitySpace.castSide … F`, with the cube map and polymers of `K'` and an external
family `𝔓'`, equals the density on `S` at `F` with those of `K` and a family `𝔓` of the same sum
`∑_{X ∈ 𝒫} 𝔓(X, 0)`, at the charges `e'` and `e`, at the zero external connection. The density
twin of `chamberTerminalDensity_castSide`: the coarse side, the type of the values, is kept. -/
theorem chamberInputDensity_castSide (ρ μk : ℝ) (L k : ℕ) [NeZero L] {n N M K n' N' K' : ℕ}
    [NeZero n] [NeZero N] [NeZero K] [NeZero n'] [NeZero N'] [NeZero K'] (S : ℕ) [NeZero S]
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] {e e' ε α κ R₀ : ℝ}
    [Fact (∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    [Fact (∀ g : ActivityLeg (n' * N') (n' * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e' ^ (-1 / 4 : ℝ)) (e' ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (hn : n = n') (hN : N = N') (hK : K = K') (he : e = e') (hT : n * N = L ^ k * S)
    (hT' : n' * N' = L ^ k * S) (F : chamberRealActivitySpace n N M K e ε α κ R₀)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ)
    (𝔓 : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) → ℂ)
    (𝔓' : Finset (Fin 3 → ZMod K') → (LatticeLink (Fin 3 → ZMod (n' * N')) (Fin 3) → ℂ) → ℂ)
    (h𝔓 : ∑ X ∈ connectedPolymers K', 𝔓' X 0 = ∑ X ∈ connectedPolymers K, 𝔓 X 0)
    (A : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ) :
    chamberInputDensity ρ μk L k S (n' * M) hT' (fun x ↦ cubeIndex (n' * M) K' x.1) e' α αχ
        εv m (connectedPolymers K') 𝔓'
        (extendFamily _ (chamberRealActivitySpace.castSide hn hN hK he F).1.1)
        (extendFamily_mem_even_of_mem_chamberActivitySpace
          (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A 0 =
      chamberInputDensity ρ μk L k S (n * M) hT (fun x ↦ cubeIndex (n * M) K x.1) e α αχ εv m
        (connectedPolymers K) 𝔓 (extendFamily _ F.1.1)
        (extendFamily_mem_even_of_mem_chamberActivitySpace
          (chamberRealActivitySpace.val_mem_chamberActivitySpace F)) A 0 := by
  subst hn hN hK he
  exact chamberInputDensity_congr_of_apply_eq ρ μk L k S (n * M) hT _ e α αχ εv m _ 𝔓' 𝔓 _ _
    _ _ A 0 h𝔓 fun _ ↦ rfl

/-- **The exact step for every real pair activity in the ball** (QED3.tex 31a47c5
eq:rgnl-exact-step l.12702–12706, `𝐓_k^x 𝓕_k^x[ε^v, m, 𝓔] = 𝓕_{k+1}^x[ε^{v,+}, m⁺, 𝓔⁺]`, with the
activity a member of the real pair space `K_k^x`, l.8665–8668, of norm at most `q^{1/4-7ε}`,
l.11236–11268): the frozen typing `eventually_stepTransform_chamberInputDensity_eq_succ`, in the
same frame and binder order, with its three hypotheses on the activity (membership in
`K_k^{x,ℂ}`, reality, the activity ball) discharged for `𝓔 = E` by
`chamberRealActivitySpace.val_mem_chamberActivitySpace`,
`chamberRealActivitySpace.isRealFamily_extendFamily` and
`chamberRealActivitySpace.activityNorm_le_ofReal_of_norm_le`. The density twin of
`eventually_chamberTerminalDensity_succ_eq_setIntegral_of_mem_chamberRealActivitySpace`; the
weaker-than-print items of the frozen typing apply (`k ≥ 1`; the cube threshold `M = L^j`
eventually and the charge ceiling existential; `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)`;
`1 - ε < α`). -/
theorem eventually_stepTransform_chamberInputDensity_eq_succ_of_mem_realSpace :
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
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀ (torusBlockIndex L (M * K'))
          (chamberStepBlockPhase L k (M * K') q αχ A' C') (1 / L) L
          (chamberStepOutgoingPhase L k (M * K') q A')
          (fun ζ ↦ chamberInputDensity ρ μk L k (L * (M * K')) (L ^ k * M) rfl
            (fun x ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α αχ (εv : ℂ) (m : ℂ)
            (connectedPolymers (L * K')) 𝔓 (extendFamily _ E.1.1)
            (extendFamily_mem_even_of_mem_chamberActivitySpace
              (chamberRealActivitySpace.val_mem_chamberActivitySpace E))
            (chamberBlockField L (M * K') k bE A' ζ)
            (connectionScale L (L ^ k) (M * K') (C', 0)).1) =
      chamberInputDensity ρ (L * μk) L (k + 1) (M * K') (L * L ^ k * M)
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
          h𝓔p A' C' := by
  intro ρ hρ hρ1 L _ hL hL8 hL2400 ε hε hε' α hα hα1 κb _ bE hbE κ hκ hκL
  filter_upwards [eventually_stepTransform_chamberInputDensity_eq_succ ρ hρ hρ1 L hL hL8 hL2400 ε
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


/-- **The exact step at the data of the pair trajectory, with the window asked below a level `n`
only** (QED3_supplement.tex 4c4750b l.4977: the hypothesis `|m_j| ≤ w_j` for `j < k` of Step 1 of
the proof of Proposition 6.3; QED3.tex 31a47c5 l.13603–13605): the statement of
`exists_chargeCeiling_stepTransform_chamberInputDensity_eq_succ_flowPairActivity` at every level
`j + 2 ≤ n ≤ k_*` for a mass sequence in the window below `n` only; same frame, binders,
hypotheses and weaker-than-print items. Proof: as at the stop, the norm bound of `𝓔_{j+1}` taken
at the sequence equal to `μ` below `n` and to `0` from `n` on (in the window below `k_*`), which
has the same `𝓔_{j+1}` (`chamberFlowPairActivity_congr`). The statement at the stop is the case
`n = k_*`. -/
theorem exists_chargeCeiling_stepTransform_chamberInputDensity_eq_succ_flowPairActivity_of_le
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
      ∀ n, n ≤ stopLevel L m r T K vK → ∀ μ : ℕ → ℝ, (∀ i < n,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ j, j + 2 ≤ n →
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
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 (depthLogCharge L vK (K - (j + 1)) ^ p0)
          (torusBlockIndex L ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
          (chamberStepBlockPhase L (j + 1) ((L ^ m) * (chamberFlowSide L m T K (j + 1)))
            (Real.exp (-depthLogCharge L vK (K - (j + 1)))) αχ A' 0) (1 / L) L
          (chamberStepOutgoingPhase L (j + 1) ((L ^ m) * (chamberFlowSide L m T K (j + 1)))
            (Real.exp (-depthLogCharge L vK (K - (j + 1)))) A')
          (fun ζ ↦
          chamberInputDensity ρ μk L (j + 1) (L * ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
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
              (0, 0)).1) =
      chamberInputDensity ρ (L * μk) L ((j + 1) + 1) ((L ^ m) *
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
          h𝓔p A' 0 := by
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
    (eventually_stepTransform_chamberInputDensity_eq_succ_of_mem_realSpace ρ hρ
      hρ1 L hL hL8 hL2400 ε hε hεbar α hα hα1 bE hbE κd hκd1 hκd2)
  filter_upwards [HGm, exists_chargeCeiling_norm_chamberFlowPairActivity_le_of_rate hρ hρ1.le L
    hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m HG HN
  intro p0
  have hLm : NeZero (L ^ m) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  refine (@HG hLm).elim fun ē₀ hG ↦ (HN p0).elim fun ēN hN ↦
    (exists_chargeCeiling_integratedStep_conditions hε hεbar p0).elim fun ēc hc ↦
    ⟨min ē₀ (min ēN ēc), lt_min hG.1 (lt_min hN.1 hc.1), fun r T K vK mbar hvK hr hscale h31 hT
      hK hmbar hstop nl hnl μ hμ j hj0 μk m₀ hμk hμk0 hμk1 αχ hχ εv 𝔓 A' hA' ↦ ?_⟩
  have hj : j + 2 ≤ stopLevel L m r T K vK := hj0.trans hnl
  obtain ⟨μ', hμ'⟩ : ∃ μ' : ℕ → ℝ, μ' = fun i ↦ if i < nl then μ i else 0 := ⟨_, rfl⟩
  have hw : ∀ i < stopLevel L m r T K vK,
      |μ' i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε) := by
    intro i _
    subst hμ'
    dsimp only
    split_ifs with hi
    · exact hμ i hi
    · rw [abs_zero]
      exact Real.rpow_nonneg (Real.exp_pos _).le _
  have hact : ∀ i, i < nl → μ' i = μ i := fun i hi ↦ by
    subst hμ'
    exact ite_eq_left hi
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
    (hstop.trans ((min_le_right _ _).trans (min_le_left _ _))) μ' hw (j + 1) (by omega)
  rw [chamberFlowPairActivity_congr ρ L m T K vK ε α κd bE mbar p0 (j + 1)
    fun i hi ↦ hact i (by omega)] at hB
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

/-- **The exact step at the data of the pair trajectory** (QED3.tex 31a47c5 eq:rgnl-exact-step
l.12702–12706 along the trajectory of prop:rgfl-continuation l.13602–13634; the density form of
thm:term-density, proof l.14174–14181): at every level `k = j + 1 ≥ 1` with `j + 2 ≤ k_*`, the
frozen typing `eventually_stepTransform_chamberInputDensity_eq_succ` holds at the cube side
`M = L^m`, the sides `K' = K'_{j+1}`, `K'' = K'_{j+2}`, the charge `q = e_{j+1}`, the box radius
`p₀ = v̂_{K-(j+1)}^{p₀}`, the decay rate `κ_d`, the zero external connection `C' = 0`, the activity
`𝓔 = 𝓔_{j+1}` of the pair trajectory along the mass sequence `μ` and its mass `m = μ_{j+1}`: the
block transformation of the input density of level `j + 1` at the photon block fields is the input
density of level `j + 2` at the step's output data, as elements of the even algebra. The density
twin of `exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_chamberFlowPairActivity`,
with the same frame, binders and discharges; its weaker-than-print items apply (the free step data
`μ_k = L^k m₀ ∈ (0, 1/L]`, `α_χ` with `e^{i q α_χ} = -1`, `ε^v`, `𝔓` and the background
`A' ∈ Dom_{j+2}` are binders; the mass sequence is GIVEN in the window; the existential frame;
the hypotheses of prop:rgfl-scales, `v_K ≥ 1`, `r ≥ 2`, `m̄ > 0`; `4 ^ 8 ≤ L`,
`2400 ≤ L ^ (1/8 - 3/400)` and `1 - ε < α`). -/
theorem exists_chargeCeiling_stepTransform_chamberInputDensity_eq_succ_flowPairActivity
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
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 (depthLogCharge L vK (K - (j + 1)) ^ p0)
          (torusBlockIndex L ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
          (chamberStepBlockPhase L (j + 1) ((L ^ m) * (chamberFlowSide L m T K (j + 1)))
            (Real.exp (-depthLogCharge L vK (K - (j + 1)))) αχ A' 0) (1 / L) L
          (chamberStepOutgoingPhase L (j + 1) ((L ^ m) * (chamberFlowSide L m T K (j + 1)))
            (Real.exp (-depthLogCharge L vK (K - (j + 1)))) A')
          (fun ζ ↦
          chamberInputDensity ρ μk L (j + 1) (L * ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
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
              (0, 0)).1) =
      chamberInputDensity ρ (L * μk) L ((j + 1) + 1) ((L ^ m) *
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
          h𝓔p A' 0 := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards
    [exists_chargeCeiling_stepTransform_chamberInputDensity_eq_succ_flowPairActivity_of_le hρ hρ1 L
      hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m H
  intro p0
  obtain ⟨ē, hē, H'⟩ := H p0
  exact ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop μ hμ ↦
    H' r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop _ le_rfl μ hμ⟩

/-- **The output density of the step is the native density of the next level, with the window
asked below a level `n` only** (QED3_supplement.tex 4c4750b l.4977; QED3.tex 31a47c5
l.13603–13605): the statement of
`exists_chargeCeiling_chamberInputDensity_stepActivity_eq_flowPairActivity_of_rate` at every level
`j + 1 < n ≤ k_*` for a mass sequence in the window below `n` only; same frame, binders,
hypotheses and weaker-than-print items. Proof: as at the stop, with the activity identification
at the level `n` (`exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate_of_le`). The
statement at the stop is the case `n = k_*`. -/
theorem exists_chargeCeiling_chamberInputDensity_stepActivity_eq_flowPairActivity_of_le
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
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
      ∀ n, n ≤ stopLevel L m r T K vK → ∀ μ : ℕ → ℝ, (∀ i < n,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ j, j + 1 < n →
      ∀ h : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
        m + 2 ≤ T + (K - (j + 1 + 1)),
    haveI hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
    haveI hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
        (by exact_mod_cast h.1)))) (Real.rpow_pos_of_pos he _)) four_pos
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
      ⟨legWeight_pos hw hw₁ hw₂⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
        (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact one_pos
        · exact legWeight_pos hw hw₁ hw₂ b⟩
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε (j + 1)
      ∀ (m₀ : ℝ), m₀ = depthMass L mbar K →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
        αχ = (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) →
      ∀ (μk : ℝ) (αχ' : Set.powersetCard (Fin 3) 1 → ℝ) (εv ms : ℂ)
        (𝔓 : Finset (Fin 3 → ZMod (chamberFlowSide L m T K (j + 1))) →
          (LatticeLink (Fin 3 → ZMod (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1))))
            (Fin 3) → ℂ) → ℂ)
        (𝔓' : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (j + 1 + 1))) →
          (LatticeLink (Fin 3 → ZMod (L ^ (j + 1 + 1) *
            (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))))) (Fin 3) → ℂ) → ℂ),
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1)), 𝔓' X 0 =
        ∑ X ∈ connectedPolymers (chamberFlowSide L m T K (j + 1)), 𝔓 X 0 →
      ∀ A' ∈ chamberPhotonDomain L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1))
          (L * L ^ (j + 1)) (by ring) (L ^ m)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α,
    haveI : DecidablePred fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
        (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m))
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
      ∀ h𝓔p : ∀ Y ζ,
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
      chamberInputDensity ρ μk L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1))
          (L * L ^ (j + 1) * L ^ m)
          (show L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) =
            L ^ (j + 1 + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) by ring)
          (fun x ↦ cubeIndex (L * L ^ (j + 1) * L ^ m) (chamberFlowSide L m T K (j + 1)) x.1)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) α αχ' εv ms
          (connectedPolymers (chamberFlowSide L m T K (j + 1))) 𝔓
          (stepActivity (fun x : ChamberSite (L ^ (j + 1) * (L * ((L ^ m) *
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
                (j + 1)).1.1))
          h𝓔p A' 0 =
        chamberInputDensity ρ μk L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1))
          (L ^ (j + 1 + 1) * L ^ m) (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
          (fun x ↦ cubeIndex (L ^ (j + 1 + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1 + 1))
            x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) α αχ' εv ms
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1))) 𝔓'
          (extendFamily _
            (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A' 0 := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  refine (exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate_of_le hρ hρ1 L hL
    hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).mono fun m hm p0 ↦ ?_
  obtain ⟨ē, hē, H⟩ := hm p0
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop nl hnl μ hμ j hj h ↦ ?_⟩
  obtain ⟨F, hF, hcast⟩ :=
    (H r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop nl hnl μ hμ).2.2 j hj h
  intro m₀ hm₀ αχ hαχ μk αχ' εv ms 𝔓 𝔓' h𝔓 A' hA' h𝓔p
  subst hm₀ hαχ
  have hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
  have he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
  have hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
        (by exact_mod_cast h.1)))) (Real.rpow_pos_of_pos he _)) four_pos
  have hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hl : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
      ⟨legWeight_pos hw hw₁ hw₂⟩
  have hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
        (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact one_pos
        · exact legWeight_pos hw hw₁ hw₂ b⟩
  have hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
  have hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε (j + 1)
  have hpos : (0 : ℝ) < (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1))) :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (Real.exp_pos _)
  have hdom := prod_zero_mem_connectionDomain_of_mem_chamberPhotonDomain_of_eq L (j + 1 + 1)
    (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (L * L ^ (j + 1)) (by ring) hpos
    (Real.rpow_pos_of_pos hpos (-1 + 2 * ε)) (Real.rpow_pos_of_pos hpos (-1 + 3 * ε)) hA'
  have hside := chamberInputDensity_castSide ρ μk L (j + 1 + 1)
    (L ^ m * chamberFlowSide L m T K (j + 1)) (pow_succ' L (j + 1)).symm
    (show L ^ m * chamberFlowSide L m T K (j + 1) =
        L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1)) by
      rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
    (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
    (show (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1))) =
        Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))) by
      have hs : K - (j + 1) = K - (j + 1 + 1) + 1 := by omega
      rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1 + 1)),
        Real.sqrt_eq_rpow, mul_comm])
    (show L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) =
        L ^ (j + 1 + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) by ring)
    (show L ^ (j + 1 + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))) =
        L ^ (j + 1 + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) by
      rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring) F αχ' εv ms 𝔓 𝔓' h𝔓 A'
  refine (chamberInputDensity_congr_of_apply_eq ρ μk L (j + 1 + 1)
    (L ^ m * chamberFlowSide L m T K (j + 1)) (L * L ^ (j + 1) * L ^ m)
    (show L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) =
      L ^ (j + 1 + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) by ring)
    (fun x ↦ cubeIndex (L * L ^ (j + 1) * L ^ m) (chamberFlowSide L m T K (j + 1)) x.1)
    ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) α αχ' εv ms
    (connectedPolymers (chamberFlowSide L m T K (j + 1))) 𝔓 𝔓 _ (extendFamily _ F.1.1) h𝓔p
    (extendFamily_mem_even_of_mem_chamberActivitySpace
      (chamberRealActivitySpace.val_mem_chamberActivitySpace F)) A' 0 rfl fun X ↦ ?_).trans
    (hside.symm.trans ?_)
  · exact ((extendFamily_apply_of_mem F.1.1 hdom).trans
      ((congrFun (congrFun hF X) ⟨_, hdom⟩).trans ((restrictFamily_apply _ _ X ⟨_, hdom⟩).trans
        (pairStepSum_eq_stepActivity ρ L α bE (L ^ m) (j + 1) (chamberFlowSide L m T K (j + 1))
          (hd := fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset)
          (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
          (depthLogCharge L vK (K - (j + 1)) ^ p0) (μ (j + 1))
          (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1 X _)))).symm
  · exact congrArg (fun x : chamberFlowPairSpace L m T K vK ε α κd (j + 1 + 1) ↦
      chamberInputDensity ρ μk L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1))
        (L ^ (j + 1 + 1) * L ^ m) (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (fun y ↦ cubeIndex (L ^ (j + 1 + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1 + 1))
          y.1)
        (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) α αχ' εv ms
        (connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1))) 𝔓' (extendFamily _ x.1.1)
        (extendFamily_mem_even_of_mem_chamberActivitySpace
          (chamberRealActivitySpace.val_mem_chamberActivitySpace x)) A' 0)
      hcast.symm

/-- WEAKER than the print, said first: only the ACTIVITY part of "Its coupling maps are the actual
trajectory maps" (l.14185–14186) is stated. FREE DATA: the reference mass `μ_k`, the output
character `α_χ'`, the vacuum `ε^v` and the mass `m_s` (complex) are arbitrary and the same on both
sides; the external families are TWO families, `𝔓` on the output side of the step and `𝔓'` on the
native side of level `j + 2`, tied only by `∑_X 𝔓'(X, 0) = ∑_X 𝔓(X, 0)`; both densities are read
at the zero external connection only. The frame and the hypotheses on `L` are those of
`exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_chamberFlowPairActivity_of_rate`.

**The output density of the step is the native density of the next level, read at the output
side** (QED3.tex 31a47c5 thm:term-density, proof l.14182–14186, along eq:rgfl-slot-recursion
l.13536–13540 and eq:rgnl-full-step l.12651–12653; QED3_supplement.tex l.4981): for every level
`j + 1 < k_*` and every background `A' ∈ Dom_{j+2}` on the output torus of the step, the input
density of level `j + 2` on the output side `L^m K'_{j+1}` of the step with the activity
`stepActivity` of the incoming `𝓔_{j+1}` equals the input density of level `j + 2` with the fine
torus `L^{j+2} (L (L^m K'_{j+2}))`, the cube map, polymers and family `𝔓'` of that level and the
activity `𝓔_{j+2}` of the pair trajectory, on the same coarse side `L^m K'_{j+1}` (its presentation
`L^{j+2} (L (L^m K'_{j+2})) = L^{j+2} (L^m K'_{j+1})` by `K'_{j+1} = L K'_{j+2}`), at `A'` and
the zero external connection, as elements of the even algebra. The density twin of
`exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_chamberFlowPairActivity_of_rate`.
Proof: as there, with `chamberInputDensity_congr_of_apply_eq` and `chamberInputDensity_castSide`
(the coarse side kept) in place of the integrated congruence and side change. -/
theorem exists_chargeCeiling_chamberInputDensity_stepActivity_eq_flowPairActivity_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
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
      ∀ μ : ℕ → ℝ, (∀ i < stopLevel L m r T K vK,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ j, j + 1 < stopLevel L m r T K vK →
      ∀ h : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
        m + 2 ≤ T + (K - (j + 1 + 1)),
    haveI hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
    haveI hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
        (by exact_mod_cast h.1)))) (Real.rpow_pos_of_pos he _)) four_pos
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
      ⟨legWeight_pos hw hw₁ hw₂⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
        (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact one_pos
        · exact legWeight_pos hw hw₁ hw₂ b⟩
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε (j + 1)
      ∀ (m₀ : ℝ), m₀ = depthMass L mbar K →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
        αχ = (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) →
      ∀ (μk : ℝ) (αχ' : Set.powersetCard (Fin 3) 1 → ℝ) (εv ms : ℂ)
        (𝔓 : Finset (Fin 3 → ZMod (chamberFlowSide L m T K (j + 1))) →
          (LatticeLink (Fin 3 → ZMod (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1))))
            (Fin 3) → ℂ) → ℂ)
        (𝔓' : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (j + 1 + 1))) →
          (LatticeLink (Fin 3 → ZMod (L ^ (j + 1 + 1) *
            (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))))) (Fin 3) → ℂ) → ℂ),
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1)), 𝔓' X 0 =
        ∑ X ∈ connectedPolymers (chamberFlowSide L m T K (j + 1)), 𝔓 X 0 →
      ∀ A' ∈ chamberPhotonDomain L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1))
          (L * L ^ (j + 1)) (by ring) (L ^ m)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α,
    haveI : DecidablePred fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
        (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m))
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
      ∀ h𝓔p : ∀ Y ζ,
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
      chamberInputDensity ρ μk L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1))
          (L * L ^ (j + 1) * L ^ m)
          (show L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) =
            L ^ (j + 1 + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) by ring)
          (fun x ↦ cubeIndex (L * L ^ (j + 1) * L ^ m) (chamberFlowSide L m T K (j + 1)) x.1)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) α αχ' εv ms
          (connectedPolymers (chamberFlowSide L m T K (j + 1))) 𝔓
          (stepActivity (fun x : ChamberSite (L ^ (j + 1) * (L * ((L ^ m) *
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
                (j + 1)).1.1))
          h𝓔p A' 0 =
        chamberInputDensity ρ μk L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1))
          (L ^ (j + 1 + 1) * L ^ m) (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
          (fun x ↦ cubeIndex (L ^ (j + 1 + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1 + 1))
            x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) α αχ' εv ms
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1))) 𝔓'
          (extendFamily _
            (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A' 0 := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards
    [exists_chargeCeiling_chamberInputDensity_stepActivity_eq_flowPairActivity_of_le hρ hρ1 L hL
      hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m H
  intro p0
  obtain ⟨ē, hē, H'⟩ := H p0
  exact ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop μ hμ ↦
    H' r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop _ le_rfl μ hμ⟩

/-- WEAKER THAN THE PRINT, said first: the external families `𝔓_i` are PARAMETERS, one per level,
constrained only by the print's clause `𝔓_i(X, 0) = 0` (l.13612–13613); the masses are the produced
masses `m_i` from an initial mass `m_in` and the vacua the produced vacua from `ε_in^v`, and the
window `|m_i| ≤ e_i^{3/4-8ε}` below a level `n` with `j + 2 ≤ n ≤ k_*` is a PREMISE (the print's
`|m_j| ≤ w_j` for `j < k`, QED3_supplement.tex l.4977). The frame is that of the two composed
statements: an existential
threshold on `m`, then `p₀`, a ceiling `ē` asked of `e_{k_*}`, the hypotheses of prop:rgfl-scales.

**The exact step between the native densities of two consecutive levels of the pair trajectory,
at the density level** (QED3.tex 31a47c5 eq:rgnl-exact-step l.12702–12706 along thm:term-density,
proof l.14173–14186, at `a = 0` and the levels `1 ≤ j + 1 < k_*`; QED3_supplement.tex l.4981,
`𝓕_k = 𝐓_{k-1} ⋯ 𝐓_0 𝓕_0` on `Dom_k`, one factor). The NATIVE density of level `i` is the input
density with the fine torus `L^i (L (L^m K'_i))`, the reference mass `L^i m̄_K`, the charge `e_i`,
the character `π/e_i`, the produced vacuum `ε^v_i`, the produced mass `m_i`, the family `𝔓_i` and
the pair activity `𝓔_i`, at the zero external connection; it is READ at a coarse side `S` with
`L (L^m K'_i) = S` by taking `S` as its coarse side (the fine torus `L^i (L (L^m K'_i)) = L^i S`
as a proof). For every side `S` with `S = L^m K'_{j+1}` and `S = L (L^m K'_{j+2})` and every
`B ∈ Dom_{j+2}` on `S`: the native density of level `j + 2` read at `S`, at `B`, equals the block
transformation of level `j + 1` (radius `v̂_{K-(j+1)}^{p₀}`, charge `e_{j+1}`, character
`π/e_{j+1}`, zero external connection) of the native density of level `j + 1` read at `L S`, at
the photon block fields `A^min_{j+1}(B) + Sq_{j+1} ζ` — as elements of the even algebra over the
sites of `S`. The density twin of
`exists_chargeCeiling_chamberTerminalDensity_flowPairNative_succ_eq_setIntegral`. Proof: the exact
step at the trajectory
(`exists_chargeCeiling_stepTransform_chamberInputDensity_eq_succ_flowPairActivity_of_le`) at the
reference mass `L^{j+1} m̄_K` and the character `π/e_{j+1}`, its output read as the native density
of level `j + 2`
(`exists_chargeCeiling_chamberInputDensity_stepActivity_eq_flowPairActivity_of_le`), the
slots as in the integrated statement. HYPOTHESES ON `L`: odd, and the print's condition
`c_fl L^{-3/8+6/200} ≤ 1/16` (l.13377) alone (`four_pow_le_and_le_rpow_of_flowParameter`). -/
theorem exists_chargeCeiling_chamberInputDensity_flowPairNative_succ_eq_stepTransform_of_le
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
      ∀ n, n ≤ stopLevel L m r T K vK → ∀ mIn εIn : ℝ, (∀ i < n,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ j, j + 2 ≤ n →
      ∀ (S : ℕ) [NeZero S] (hS : S = L ^ m * chamberFlowSide L m T K (j + 1))
        (hS' : S = L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1)))
        (B : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      B ∈ chamberPhotonDomain L (j + 1 + 1) S (L ^ (j + 1 + 1)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) ε α →
      chamberInputDensity ρ ((L : ℝ) ^ (j + 1 + 1) * depthMass L mbar K) L (j + 1 + 1) S
          (L ^ (j + 1 + 1) * L ^ m) (by rw [hS'])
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
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) B 0 =
        stepTransform (s := Fin 2 ⊕ Fin 2) 1 (depthLogCharge L vK (K - (j + 1)) ^ p0)
          (torusBlockIndex L S)
          (chamberStepBlockPhase L (j + 1) S (Real.exp (-depthLogCharge L vK (K - (j + 1))))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) B 0) (1 / L) L
          (chamberStepOutgoingPhase L (j + 1) S (Real.exp (-depthLogCharge L vK (K - (j + 1)))) B)
          (fun ζ ↦ chamberInputDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
            (L * S) (L ^ (j + 1) * L ^ m) (by rw [hS])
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
            (chamberBlockField L S (j + 1) bE B ζ) 0) := by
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
    [exists_chargeCeiling_stepTransform_chamberInputDensity_eq_succ_flowPairActivity_of_le
      hρ hρ1 L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα,
    exists_chargeCeiling_chamberInputDensity_stepActivity_eq_flowPairActivity_of_le
      hρ hρ1.le L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m H1m H2m
  intro p0
  obtain ⟨ē₁, hē₁, H1⟩ := H1m p0
  obtain ⟨ē₂, hē₂, H2⟩ := H2m p0
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop
    nl hnl mIn εIn hμ 𝔓 h𝔓 j hj S _ hS hS' B hB ↦ ?_⟩
  subst hS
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
  have hB' : B ∈ chamberPhotonDomain L (j + 1 + 1)
      (L ^ m * chamberFlowSide L m T K (j + 1)) (L * L ^ (j + 1)) (by ring) (L ^ m)
      ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α := by
    have hce := hc (L ^ (j + 1 + 1)) (L * L ^ (j + 1)) rfl (by ring)
      (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) (by ring)
    rw [hsucc, ← hce]
    exact hB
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
    (hstop.trans (min_le_left _ _))
    nl hnl (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1) hμ j hj
    ((L : ℝ) ^ (j + 1) * depthMass L mbar K) (depthMass L mbar K) rfl hμk0 hμk1
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
    (fun _ ↦ hχq _ (Real.exp_pos _).ne')
    (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (j + 1)) (𝔓 (j + 1))
    B hB'
  have hO := H2 r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_right _ _))
    nl hnl (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1) hμ j
    (by omega) ⟨hL1, hlog, hj1.1, hj1.2⟩ (depthMass L mbar K) rfl
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) rfl
    ((L : ℝ) * ((L : ℝ) ^ (j + 1) * depthMass L mbar K))
    ((L : ℝ) ^ (-(1 / 2) : ℝ) •
      fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
    ((L : ℂ) ^ 3 *
      ((chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (j + 1) : ℂ) +
        chamberVacuumExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (j + 1)).1.1 +
        (sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K (j + 1))
          (depthLogCharge L vK (K - (j + 1)) ^ p0) : ℂ)))
    ((L : ℂ) * (((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (j + 1)).1 : ℂ) +
      chamberMassExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
        (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
        (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
          (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
          (j + 1)).1.1))
    (chamberExternalStep ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1)
      (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1))))
      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
      (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓 (j + 1)))
    (𝔓 (j + 1 + 1))
    (sum_eq_sum_chamberExternalStep_zero_of_forall (j + 1) (depthMass L mbar K)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))))
      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) (h𝔓 (j + 1))
      (connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1))) (h𝔓 (j + 1 + 1)))
    B hB' h𝓔p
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
  have hs0 : (connectionScale L (L ^ (j + 1)) (L ^ m * chamberFlowSide L m T K (j + 1))
      ((0 : LatticeLink (Fin 3 → ZMod (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K
        (j + 1)))) (Fin 3) → ℂ), 0)).1 = 0 := by
    funext l
    simp only [connectionScale, Pi.zero_apply, mul_zero]
  have hcongr : ∀ (μ₁ μ₂ : ℝ) (χ₁ χ₂ : Set.powersetCard (Fin 3) 1 → ℝ) (v₁ v₂ m₁ m₂ : ℂ),
      μ₁ = μ₂ → χ₁ = χ₂ → v₁ = v₂ → m₁ = m₂ →
      chamberInputDensity ρ μ₁ L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1))
          (L ^ (j + 1 + 1) * L ^ m) (by rw [← hS'])
          (fun x ↦ cubeIndex (L ^ (j + 1 + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1 + 1))
            x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) α χ₁ v₁ m₁
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1))) (𝔓 (j + 1 + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (j + 1 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) B 0 =
        chamberInputDensity ρ μ₂ L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1))
          (L ^ (j + 1 + 1) * L ^ m) (by rw [← hS'])
          (fun x ↦ cubeIndex (L ^ (j + 1 + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1 + 1))
            x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) α χ₂ v₂ m₂
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1))) (𝔓 (j + 1 + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (j + 1 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) B 0 := by
    intro μ₁ μ₂ χ₁ χ₂ v₁ v₂ m₁ m₂ h1 h2 h3 h4
    subst h1 h2 h3 h4
    rfl
  refine Eq.trans ?_ (hO.symm.trans (hstep.symm.trans ?_))
  · exact hcongr _ _ _ _ _ _ _ _ e1.symm e2.symm
      (ofReal_pow_mul_add_chamberVacuumExtraction_eq_chamberFlowPairVacuum ρ L m T K vK ε α κd bE
        mbar p0 mIn εIn j).symm
      (ofReal_mul_add_chamberMassExtraction_eq_chamberFlowPairProduced ρ L m T K vK ε α κd bE
        mbar p0 mIn j hodd hK').symm
  · rw [hs0]

/-- **The exact step between the native densities of two consecutive levels of the pair
trajectory, at the density level**: the statement of
`exists_chargeCeiling_chamberInputDensity_flowPairNative_succ_eq_stepTransform_of_le` at `n = k_*`,
the window below the stop (QED3_supplement.tex l.4977, l.4981); same frame, binders, hypotheses and
weaker-than-print items. -/
theorem exists_chargeCeiling_chamberInputDensity_flowPairNative_succ_eq_stepTransform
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
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ j, j + 2 ≤ stopLevel L m r T K vK →
      ∀ (S : ℕ) [NeZero S] (hS : S = L ^ m * chamberFlowSide L m T K (j + 1))
        (hS' : S = L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1)))
        (B : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      B ∈ chamberPhotonDomain L (j + 1 + 1) S (L ^ (j + 1 + 1)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) ε α →
      chamberInputDensity ρ ((L : ℝ) ^ (j + 1 + 1) * depthMass L mbar K) L (j + 1 + 1) S
          (L ^ (j + 1 + 1) * L ^ m) (by rw [hS'])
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
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) B 0 =
        stepTransform (s := Fin 2 ⊕ Fin 2) 1 (depthLogCharge L vK (K - (j + 1)) ^ p0)
          (torusBlockIndex L S)
          (chamberStepBlockPhase L (j + 1) S (Real.exp (-depthLogCharge L vK (K - (j + 1))))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) B 0) (1 / L) L
          (chamberStepOutgoingPhase L (j + 1) S (Real.exp (-depthLogCharge L vK (K - (j + 1)))) B)
          (fun ζ ↦ chamberInputDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
            (L * S) (L ^ (j + 1) * L ^ m) (by rw [hS])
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
            (chamberBlockField L S (j + 1) bE B ζ) 0) := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards
    [exists_chargeCeiling_chamberInputDensity_flowPairNative_succ_eq_stepTransform_of_le hρ hρ1 L
      hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m H
  intro p0
  obtain ⟨ē, hē, H'⟩ := H p0
  exact ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop mIn εIn hμ 𝔓 h𝔓 j hj ↦
    H' r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop _ le_rfl mIn εIn hμ 𝔓 h𝔓 j hj⟩

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.chamberInputDensity_castSide'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberInputDensity_castSide

/-- info:
'AbelianGauge.eventually_stepTransform_chamberInputDensity_eq_succ_of_mem_realSpace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.eventually_stepTransform_chamberInputDensity_eq_succ_of_mem_realSpace

/-- info:
'AbelianGauge.exists_chargeCeiling_stepTransform_chamberInputDensity_eq_succ_flowPairActivity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_stepTransform_chamberInputDensity_eq_succ_flowPairActivity

/-- info:
'AbelianGauge.exists_chargeCeiling_chamberInputDensity_stepActivity_eq_flowPairActivity_of_rate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_chamberInputDensity_stepActivity_eq_flowPairActivity_of_rate

/-- info:
'AbelianGauge.exists_chargeCeiling_chamberInputDensity_flowPairNative_succ_eq_stepTransform'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_chamberInputDensity_flowPairNative_succ_eq_stepTransform

/-- info:
'AbelianGauge.exists_chargeCeiling_stepTransform_chamberInputDensity_eq_succ_flowPairActivity_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_stepTransform_chamberInputDensity_eq_succ_flowPairActivity_of_le

/-- info:
'AbelianGauge.exists_chargeCeiling_chamberInputDensity_stepActivity_eq_flowPairActivity_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_chamberInputDensity_stepActivity_eq_flowPairActivity_of_le

/-- info:
'AbelianGauge.exists_chargeCeiling_chamberInputDensity_flowPairNative_succ_eq_stepTransform_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_chamberInputDensity_flowPairNative_succ_eq_stepTransform_of_le
