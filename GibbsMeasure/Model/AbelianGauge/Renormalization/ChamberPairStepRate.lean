/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberPairStepRestriction
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMembershipRate

/-!
# The "Moreover" of the step theorem in pair form at every decay rate

The "Moreover" of thm:rgnl-current-step (QED3.tex 31a47c5 l.12717–12720) in pair form at the levels
`k ≥ 1` (`exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace`,
ChamberPairStepMembership) and its one-connection reading at a restriction
(`exists_chargeCeiling_chamberSingleStepActivity_restrictZero_mem`, ChamberPairStepRestriction)
hold at ONE existential decay rate, that of the pair correction. The print leaves the rate free in
the window of eq:rg-contraction-polymer-parameters (l.10016–10019,
`7 κ₀ + 7 ≤ κ ≤ L (κ - 6 κ₀ - 4) - 1`). This file states both at EVERY rate of the window:

* `exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace_of_rate`;
* `exists_chargeCeiling_chamberSingleStepActivity_restrictZero_mem_of_rate`.

Proofs: those of the one-rate statements, on the every-rate pair correction
`exists_restrictFamily_chamberScaledCorrection_mem_chamberActivitySpace_of_rate`; the contraction
(`chamberContraction_mem_chamberActivitySpace`) and lane C9-B's determinant theorem
(`exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_mem_chamberActivitySpace`)
already take the rate as a binder. No carrier statement is edited.

## References

* QED3.tex (31a47c5): §RGNL thm:rgnl-current-step (l.12695–12741), prop:rgnl-scaled-correction
  (l.12525–12545); §RG eq:rg-contraction-polymer-parameters (l.10016–10019).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer OddCover SimpleGraph

section EveryRate

/-- WEAKER than the print, said first: the existential frame (`γ_d`, `a'`, the threshold on
`M = L^j` and one charge ceiling, all chosen after the rate); the incoming data on `Ball_k(4)`; the
mass and vacuum lines (l.12721–12722) are not restated; the outgoing activity is the printed SUM of
eq:rgnl-full-step (l.12651–12653), not restated as the carrier's `stepActivity`; lane C9-B's
determinant theorem is used inside the proof (no determinant premise), on the carrier's cornered
convention of `chamberDeterminantTerm`; the fixed charge condition (l.12689–12691) is a hypothesis.
The rate is NOT a weakening here: every rate of the window.

**The "Moreover" of thm:rgnl-current-step in pair form at every level `k ≥ 1` and EVERY decay rate**
(QED3.tex 31a47c5 l.12717–12720, proof l.12850–12855): for every rate `κ_d` with
eq:rg-contraction-polymer-parameters (l.10016–10019), the conclusion of
`exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace` at that rate: for real
`𝓔 ∈ K_k^{x,ℂ}` with `‖𝓔‖_k^x ≤ 4 q^{1/4-7ε}` and real `|m| ≤ 4 q^{3/4-8ε}`, the family
`𝓛(R𝓔)^nat + 𝓛δE^det + E^*(m, 𝓔)` restricted to `R̃_{k+1} × 𝔛_{k+1}` is the family of an element of
`K_{k+1}^x` of norm at most `c_fl L^{-1/4+2ε} ‖𝓔‖_k^x + (L^{1/2} q)^{1/4-2ε} + q^{1/4-6ε}`
(`c_fl = 61 c_sz c₀`). BINDER ORDER: the fixed parameters (`ρ`, odd `L ≥ 4^8` with
`L^{1/8-3/400} ≥ 2400`, `α`, `αh`, the reflection eigenbasis); `∀ κ_d` with exactly the window
hypotheses; `∀ ε` (`0 < ε ≤ 1/200`, `1 - ε < α`); `∃ γ_d > 0, a' ≥ 0` (FBM1's constants, after the
rate as in the print's order l.11240–11263); `∀ᶠ M`; `∃ ē`; `∀ q ≤ ē`; `∀ C^F, C_P^{ph}, γ_w` with
`C^F ≥ 32 a' e^{27(κ_d+2)}` and the fixed charge condition; `∀ k, K', m₀, α_χ, p₀` and the orders;
the data hypotheses; `∀ m, 𝓔`; the premises; `∃ E`. THE TEXT IS A COPY (python): the statement is
ChamberPairStepMembership L79–157 verbatim except the one line L84,
`∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧`, which reads here
`∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →`; the proof is L158–297 with
the obtain of the one-rate pair correction replaced by its every-rate twin at `κ_d`.

HYPOTHESES ON `L`, named: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)`, beside the print's odd
`L ≥ 13` (l.13358) with `c_fl L^{-3/8+6/200} ≤ 1/16` and `L^{-5/8} ≤ 1/4` (l.13377–13378): they
follow from the print's condition `c_fl L^{−3/8+6/200} ≤ 1/16` (l.13377)
(`four_pow_le_and_le_rpow_of_flowParameter`). `1 - ε < α` at the levels `≥ 1`,
beside `1 - ε̄ < α < 1` with `ε̄ = 1/200` (l.20874, l.20879) and `0 < ε ≤ 1/200` (l.13374): not
decided against the print. -/
theorem exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE) :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧ (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
      ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∀ [NeZero M], ∃ ē : ℝ, 0 < ē ∧ ∀ q : ℝ, 0 < q → q ≤ ē →
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a' * Real.exp (27 * (κd + 2)) ≤ CF →
      8 * (sizeConst * count₀) * (L : ℝ) ^ 3 * determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 *
        q ^ (2 * ε) ≤ 1 →
      ∀ {k K' : ℕ} [NeZero K'] (m₀ : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (p₀ : ℝ)
        [Fact (0 < p₀)]
        [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))))]
        [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
          (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
          (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
          (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
        [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
          (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
          (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
          (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
          (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      1 ≤ k → Odd K' → 13 * L ≤ K' → (M : ℝ) * (-Real.log q) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) →
      0 ≤ m₀ → m₀ ≤ 1 / (L ^ k : ℕ) → p₀ ≤ q ^ (-ε / 4) →
      (∀ I, Complex.exp (Complex.I * q * αχ I) = -1) →
      ∀ (m : ℝ) (𝓔 : Finset (Fin 3 → ZMod (L * K')) → connectionDomain (ι := Fin 3) (L ^ k)
        (L * (M * K')) M ((L : ℝ) * M) α (connectionThreshold q ε 1) (connectionThreshold q ε 2)
        (connectionThreshold q ε 3) (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd ((L : ℝ) * M) →
      IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
        (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) α
          (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
          (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε))) (extendFamily _ 𝓔) →
      activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1)
        κd (size (L * K')) Set.univ 𝓔 ≤ ENNReal.ofReal (4 * q ^ (1 / 4 - 7 * ε)) →
      |m| ≤ 4 * q ^ (3 / 4 - 8 * ε) →
      ∃ E ∈ chamberRealActivitySpace (L * L ^ k) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd
          ((L : ℝ) * M),
        E.1 = restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)))
          (fun Y ζ ↦ chamberContraction (rfl : M * K' = M * K') q α (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
              (polymerLiftSign (L ^ k * M) (L * K')) (connectedPolymers (L * K'))
              (extendFamily _ 𝓔) Y ζ +
            reblockFamily (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
              (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
                (show L ^ k * M ≤ L * L ^ k * M by
                  rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
              (connectionScale L (L ^ k) (M * K'))
              (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ
                  (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                (determinantShift (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X ζ)) Y ζ +
            chamberScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
              (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
              (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
                (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
              (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
              (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
              (connectedPolymers (L * K')) (connectedPolymers (L * K'))
              (connectedPolymers (L * K')) (m : ℂ) 𝓔 Y ζ) ∧
        activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
              (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
              (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K') Set.univ
          E.1 ≤ ENNReal.ofReal (61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 2 * ε)) *
              activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε))
                (ofLex g).1) κd (size (L * K')) Set.univ 𝓔 +
            ENNReal.ofReal (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 2 * ε) +
              q ^ (1 / 4 - 6 * ε)) := by
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1.le
  intro κd hκd1 hκd2
  have HE :=
    exists_restrictFamily_chamberScaledCorrection_mem_chamberActivitySpace_of_rate
      ![6, 6 * √2, 6 * √2, 6] ρ sum_smul_bondDirection_standard hρ standardWeights_pos
      (by rw [show (Fin.last (2 + 1) : Fin 4) = 3 from rfl]; norm_num)
      (abs_le.2 ⟨by linarith, hρ1⟩) L hL hL8 hα0 hα1 hα0 hα1 bE hbE κd hκd1 hκd2
  have hd0 : 0 ≤ decay₀ := decay₀_nonneg
  have hκ0 : decay₀ ≤ κd := by linarith
  have hκL : κd ≤ L * (κd - decay₀ - 1) := by
    have h : (L : ℝ) * (κd - 6 * decay₀ - 4) ≤ L * (κd - decay₀ - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  intro ε hε hεbar hα
  obtain ⟨γd, hγd, a', ha', hZ, H⟩ :=
    exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_mem_chamberActivitySpace
      hρ hρ1 L hL hL5 hε hεbar hαh0 hαh1
  refine ⟨γd, hγd, a', ha', hZ, ?_⟩
  obtain ⟨ē₀, hē₀, H2⟩ := H κd hκ0 hκL
  have hT : ∀ᶠ M in Filter.map (L ^ ·) atTop, L ∣ M ∧ Odd (M / L) ∧ 4 * L < M ∧ Odd M ∧
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κd + 2) ≤ (M : ℝ) := by
    rw [Filter.eventually_map]
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt
      (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κd + 2))
      (by exact_mod_cast hL1 : (1 : ℝ) < L)
    filter_upwards [eventually_ge_atTop (j + 2)] with i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    have hdiv : L ^ (j + 2 + d) / L = L ^ (j + 1 + d) := by
      rw [show j + 2 + d = (j + 1 + d) + 1 by ring, pow_succ, Nat.mul_div_cancel _ (by omega)]
    refine ⟨dvd_pow_self L (by omega), by rw [hdiv]; exact hL.pow, ?_, hL.pow, ?_⟩
    · calc 4 * L < L * L := by nlinarith
        _ = L ^ 2 := (sq L).symm
        _ ≤ L ^ (j + 2 + d) := Nat.pow_le_pow_right (by omega) (by omega)
    · calc fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κd + 2) ≤ (L : ℝ) ^ j := hj.le
        _ ≤ (L : ℝ) ^ (j + 2 + d) :=
          pow_le_pow_right₀ (by exact_mod_cast hL1.le) (by omega)
        _ = ((L ^ (j + 2 + d) : ℕ) : ℝ) := by push_cast; rfl
  filter_upwards [HE, hT] with M hME hMT
  intro _
  obtain ⟨hLM, hMLodd, h4L, hModd, hthr⟩ := hMT
  obtain ⟨ē₁, hē₁, H1⟩ := hME ε hε hεbar
  obtain ⟨ē₂, hē₂, H3⟩ := exists_chargeCeiling_contractionConditions hε (L : ℝ) (M : ℝ)
  obtain ⟨ē₃, hē₃, H4⟩ := exists_chargeCeiling_levelZeroDeterminantGain hε (M : ℝ)
  refine ⟨min (min ē₁ ē₀) (min ē₂ ē₃), lt_min (lt_min hē₁ hē₀) (lt_min hē₂ hē₃),
    fun q hq hqē CF CPph γw hγw hCF hc k K' _ m₀ αχ p₀ _ _ _ _ _ _ _ hk hK'o hK'L hvol hm0 hm1
      hp₀ hχ m 𝓔 h𝓔 hr hEB hm ↦ ?_⟩
  have hq1 : q ≤ ē₁ := hqē.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hq0 : q ≤ ē₀ := hqē.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hq2 : q ≤ ē₂ := hqē.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hq3 : q ≤ ē₃ := hqē.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨he4, h160, h9, h90⟩ := H3 q hq hq2
  obtain ⟨hlog, -, hgain⟩ := H4 q hq hq3
  have hN : 13 * L ^ 2 * M ≤ L * (M * K') := by
    calc 13 * L ^ 2 * M = L * M * (13 * L) := by ring
      _ ≤ L * M * K' := Nat.mul_le_mul_left _ hK'L
      _ = L * (M * K') := by ring
  have hν : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48 := by
    have : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega) k
    positivity
  have hν48 : ((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48 * (48 * ((L ^ k * M : ℕ) : ℝ) ^ 3) =
      (M : ℝ) ^ 3 := by
    have : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega) k
    push_cast at this ⊢
    have h' : (L : ℝ) ^ k ≠ 0 := this.ne'
    field_simp
  have hc0 : 0 ≤ 61 * (sizeConst * count₀) :=
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num [sizeConst]) (by unfold count₀; positivity))
  -- the contraction: the printed pair statement
  obtain ⟨-, hconM, hconR, hconN, -, -⟩ := chamberContraction_mem_chamberActivitySpace
    (n := L ^ k) (L := L) (M := M) (Nu := M * K') (Nc := K') hL.pow hL hModd hε hεbar hα hα1
    hL2400 hq he4 h160 h9 h90 rfl hN hκd1 hκd2 hν h𝓔
  -- the determinant term (lane C9-B), used inside the proof
  obtain ⟨hdetM, hdetN, hdetR⟩ := H2 CF CPph γw hγw hCF M K' hLM hMLodd h4L hthr hK'o (by omega)
    k m₀ hm0 hm1 q hq hq0 hlog he4 hgain hvol α hα0 αχ (fun I ↦ by rw [hχ I]; norm_num)
    (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
      (show L ^ k * M ≤ L * L ^ k * M by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
    (connectedPolymers (L * K')) (fun X ↦ mem_connectedPolymers)
  -- the pair correction
  obtain ⟨hcorM, hcorN, hcorR⟩ := H1 q hq hq1 (k := k) (K' := K') m₀
    (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
    (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
    le_rfl (by omega) hK'o hk (𝒴 := connectedPolymers (L * K')) (fun Y ↦ mem_connectedPolymers)
    hm0 hm1 (CT := reconstructionRowConstant L (1 - (L : ℝ)⁻¹)) (fun X ↦ mem_connectedPolymers)
    (by norm_num) rfl hν.le hν48 rfl (Λp := connectedPolymers (L * K'))
    (fun Y ↦ mem_connectedPolymers) (𝒳' := connectedPolymers (L * K'))
    (fun X ↦ mem_connectedPolymers) hp₀ (fun ν ↦ hχ _) (m : ℂ) 𝓔 h𝓔 hEB
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hm)
  have hcfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 3 * ε / 2) ≤
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 2 * ε) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1' (by linarith)) hc0
  have hconN' := hconN.trans (mul_le_mul_right hEB _)
  rw [← ENNReal.ofReal_mul (mul_nonneg hc0 (Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0 < L by omega)) _).le)] at hconN'
  obtain ⟨E₁, hE₁, hE₁eq, -⟩ := exists_mem_chamberRealActivitySpace_restrictFamily hconM
    ((hconR hr).extendFamily_restrictFamily fun ζ hζ ↦ neg_star_mem_connectionDomain hζ)
    ((activityNorm_restrictFamily _).symm.trans_le hconN')
  obtain ⟨E₂, hE₂, hE₂eq, hE₂n⟩ := exists_mem_chamberRealActivitySpace_restrictFamily hdetM hdetR
    ((activityNorm_restrictFamily _).symm.trans_le hdetN)
  obtain ⟨E₃, hE₃, hE₃eq, hE₃n⟩ := exists_mem_chamberRealActivitySpace_restrictFamily hcorM
    (hcorR hr (Complex.conj_ofReal m)) ((activityNorm_restrictFamily _).symm.trans_le hcorN)
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
  have hw : 0 ≤ fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    activityLegWeight_nonneg (Real.rpow_pos_of_pos he' _).le (Real.rpow_pos_of_pos he' _).le _
  have hdet : 8 * (Polymer.sizeConst * Polymer.count₀) * (L : ℝ) ^ 3 *
      determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * q ^ (1 / 4 : ℝ) ≤
      ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 2 * ε) := by
    have hsplit : q ^ (1 / 4 : ℝ) = q ^ (2 * ε) * q ^ (1 / 4 - 2 * ε) := by
      rw [← Real.rpow_add hq]
      congr 1
      ring
    have hpos : 0 ≤ q ^ (1 / 4 - 2 * ε) := (Real.rpow_pos_of_pos hq _).le
    have hLe : q ≤ (L : ℝ) ^ (1 / 2 : ℝ) * q :=
      le_mul_of_one_le_left hq.le (Real.one_le_rpow hL1' (by norm_num))
    calc 8 * (Polymer.sizeConst * Polymer.count₀) * (L : ℝ) ^ 3 *
          determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * q ^ (1 / 4 : ℝ)
        = (8 * (Polymer.sizeConst * Polymer.count₀) * (L : ℝ) ^ 3 *
          determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * q ^ (2 * ε)) *
            q ^ (1 / 4 - 2 * ε) := by
          rw [hsplit]
          ring
      _ ≤ 1 * q ^ (1 / 4 - 2 * ε) := mul_le_mul_of_nonneg_right hc hpos
      _ = q ^ (1 / 4 - 2 * ε) := one_mul _
      _ ≤ ((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 2 * ε) :=
          Real.rpow_le_rpow hq.le hLe (by linarith)
  refine ⟨E₁ + E₂ + E₃, add_mem (add_mem hE₁ hE₂) hE₃, ?_, ?_⟩
  · rw [Submodule.coe_add, Submodule.coe_add, hE₁eq, hE₂eq, hE₃eq]
    rfl
  · rw [Submodule.coe_add, Submodule.coe_add, ENNReal.ofReal_add (Real.rpow_pos_of_pos he' _).le
      (Real.rpow_pos_of_pos hq _).le, ← add_assoc]
    refine (activityNorm_add_le hw _ _).trans (add_le_add ((activityNorm_add_le hw _ _).trans
      (add_le_add ?_ (hE₂n.trans (ENNReal.ofReal_le_ofReal hdet)))) hE₃n)
    rw [hE₁eq]
    exact hconN.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcfl) _)

/-- WEAKER than the print, said first: the existential frame of
`exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace_of_rate`; the map is taken at
a RESTRICTION `𝓔|₀` of a real pair activity `𝓔 ∈ K_k^x`, not at every `E ∈ K_k`. The rate is NOT a
weakening here: every rate of the window.

**`Φ_k(m, 𝓔|₀) ∈ K_{k+1}` with the norm bound of `𝓔⁺`, at EVERY decay rate** (QED3.tex 31a47c5
l.13700–13705, one step: "the identified mass admits the next full step, whose restriction is the
prescribed activity"; l.12870–12876, l.8673–8678, eq:rgnl-activity-step-bound l.12719–12720): for
every rate `κ_d` with eq:rg-contraction-polymer-parameters (l.10016–10019), the conclusion of
`exists_chargeCeiling_chamberSingleStepActivity_restrictZero_mem` at that rate. BINDER ORDER: as
the pair statement above, with the `DecidablePred` order of `chamberSingleStepActivity` among the
orders. THE TEXT IS A COPY (python): the statement is ChamberPairStepRestriction L134–200 verbatim
except the one line L139 (`∃ κd` with `∧`), which reads here
`∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →`; the proof is L201–247 with
the obtain of the one-rate pair statement replaced by its every-rate twin at `κ_d`.

HYPOTHESES ON `L`, named: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)`, beside the print's odd
`L ≥ 13` (l.13358) with `c_fl L^{-3/8+6/200} ≤ 1/16` and `L^{-5/8} ≤ 1/4` (l.13377–13378): they
follow from the print's condition `c_fl L^{−3/8+6/200} ≤ 1/16` (l.13377)
(`four_pow_le_and_le_rpow_of_flowParameter`). `1 - ε < α` at the levels `≥ 1`,
beside `1 - ε̄ < α < 1` with `ε̄ = 1/200` (l.20874, l.20879) and `0 < ε ≤ 1/200` (l.13374): not
decided against the print. -/
theorem exists_chargeCeiling_chamberSingleStepActivity_restrictZero_mem_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE) :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧ (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
      ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∀ [NeZero M], ∃ ē : ℝ, 0 < ē ∧ ∀ q : ℝ, 0 < q → q ≤ ē →
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a' * Real.exp (27 * (κd + 2)) ≤ CF →
      8 * (sizeConst * count₀) * (L : ℝ) ^ 3 * determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 *
        q ^ (2 * ε) ≤ 1 →
      ∀ {k K' : ℕ} [NeZero K'] (m₀ : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (p₀ : ℝ)
        [Fact (0 < p₀)]
        [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))))]
        [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
          (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
          (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
          (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
        [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
          (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
          (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
          (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
          (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
        [DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false],
      1 ≤ k → Odd K' → 13 * L ≤ K' → (M : ℝ) * (-Real.log q) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) →
      0 ≤ m₀ → m₀ ≤ 1 / (L ^ k : ℕ) → p₀ ≤ q ^ (-ε / 4) →
      (∀ I, Complex.exp (Complex.I * q * αχ I) = -1) →
      ∀ (m : ℝ) (𝓔 : Finset (Fin 3 → ZMod (L * K')) → connectionDomain (ι := Fin 3) (L ^ k)
        (L * (M * K')) M ((L : ℝ) * M) α (connectionThreshold q ε 1) (connectionThreshold q ε 2)
        (connectionThreshold q ε 3) (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd ((L : ℝ) * M) →
      IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
        (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) α
          (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
          (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε))) (extendFamily _ 𝓔) →
      activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1)
        κd (size (L * K')) Set.univ 𝓔 ≤ ENNReal.ofReal (4 * q ^ (1 / 4 - 7 * ε)) →
      |m| ≤ 4 * q ^ (3 / 4 - 8 * ε) →
      ∃ E ∈ chamberRealSingleActivitySpace (L * L ^ k) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε
          α κd ((L : ℝ) * M),
        E.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
          (fun Y A ↦ chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ m
            (restrictZeroFamily (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
              ((L : ℝ) * M) α (connectionThreshold q ε 1) (connectionThreshold q ε 2)
              (connectionThreshold q ε 3) (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)))
              (gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) α
                (connectionThreshold q ε 1) (connectionThreshold q ε 2)
                (connectionThreshold q ε 3)) 𝓔) Y A) ∧
        activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
              (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
              (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K') Set.univ
          E.1 ≤ ENNReal.ofReal (61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 2 * ε)) *
              activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε))
                (ofLex g).1) κd (size (L * K')) Set.univ 𝓔 +
            ENNReal.ofReal (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 2 * ε) +
              q ^ (1 / 4 - 6 * ε)) := by
  intro κd hκd1 hκd2
  have H := exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace_of_rate
    hρ hρ1 L hL hL8 hL2400 hα0 hα1 hαh0 hαh1 bE hbE κd hκd1 hκd2
  intro ε hε hεbar hα
  obtain ⟨γd, hγd, a', ha', hZ, H'⟩ := H ε hε hεbar hα
  refine ⟨γd, hγd, a', ha', hZ, ?_⟩
  filter_upwards [H'] with M HM
  intro _
  obtain ⟨ē, hē, Hē⟩ := HM
  refine ⟨ē, hē, fun q hq hqē CF CPph γw hγw hCF hc k K' _ m₀ αχ p₀ _ _ _ _ _ _ _ _ hk hK'o hK'L
    hvol hm0 hm1 hp₀ hχ m 𝓔 h𝓔 hr hEB hm ↦ ?_⟩
  obtain ⟨E, hE, hEeq, hEn⟩ := Hē q hq hqē CF CPph γw hγw hCF hc m₀ αχ p₀ hk hK'o hK'L hvol hm0
    hm1 hp₀ hχ m 𝓔 h𝓔 hr hEB hm
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
  obtain ⟨E', hE', hE'eq⟩ := exists_mem_chamberRealSingleActivitySpace_apply_zero he' hE hEeq
  refine ⟨E', hE', ?_, ?_⟩
  · rw [hE'eq]
    congr 1
    funext Y A
    exact pairStepSum_apply_zero_eq_chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ m
      (fun A h ↦ mem_gaugeDomain_of_mem_connectionDomain_zero h) 𝓔 Y A
  · have hc0 : 0 ≤ 61 * (sizeConst * count₀) :=
      mul_nonneg (by norm_num) (mul_nonneg (by norm_num [sizeConst])
        (by unfold count₀; positivity))
    have ha0 : 0 ≤ 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 2 * ε) :=
      mul_nonneg hc0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hN : activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε))
        (ofLex g).1) κd (size (L * K')) Set.univ 𝓔 ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEB
    have hB : ENNReal.ofReal (61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 2 * ε) *
          (activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε))
            (ofLex g).1) κd (size (L * K')) Set.univ 𝓔).toReal +
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 2 * ε) + q ^ (1 / 4 - 6 * ε))) =
        ENNReal.ofReal (61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 2 * ε)) *
            activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε))
              (ofLex g).1) κd (size (L * K')) Set.univ 𝓔 +
          ENNReal.ofReal (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 2 * ε) +
            q ^ (1 / 4 - 6 * ε)) := by
      rw [ENNReal.ofReal_add (mul_nonneg ha0 ENNReal.toReal_nonneg)
        (add_nonneg (Real.rpow_nonneg he'.le _) (Real.rpow_nonneg hq.le _)),
        ENNReal.ofReal_mul ha0, ENNReal.ofReal_toReal hN]
    have hF := (mem_chamberRealActivitySpace.1 hE).2
    rw [hEeq] at hF
    have hfin := hEn
    rw [hEeq, activityNorm_restrictFamily, ← hB] at hfin
    rw [hE'eq, ← hB]
    exact (restrictFamily_apply_zero_mem_chamberSingleActivitySpace_of_mem he' hF hfin).2

end EveryRate

end AbelianGauge
