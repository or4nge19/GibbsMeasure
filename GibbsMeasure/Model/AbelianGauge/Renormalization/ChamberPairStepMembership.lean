/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSingleStepMembership

/-!
# The "Moreover" of the step theorem in pair form at the levels `k ≥ 1`

Weaker than the print: ONE decay rate `κ_d` (the existential rate of the pair correction
`exists_restrictFamily_chamberScaledCorrection_mem_chamberActivitySpace`), not every rate of
eq:rg-contraction-polymer-parameters (QED3.tex 31a47c5 l.10016–10019); the incoming data on
`Ball_k(4)`; an existential frame (the constants `γ_d`, `a'`, the threshold on `M = L^j`, one
charge ceiling); the mass and vacuum lines eq:rgnl-mass-step-bound, eq:rgnl-vacuum-step-bound
(l.12721–12722) are not restated here.

thm:rgnl-current-step (l.12695–12741) says: "Moreover `𝓔⁺ ∈ K_{k+1}^x` and
`‖𝓔⁺‖_{k+1}^x ≤ c_fl L^{-1/4+2ε} ‖𝓔‖_k^x + e_{k+1}^{1/4-2ε} + e_k^{1/4-6ε}`" (l.12717–12720),
for the outgoing activity `𝓔⁺ = 𝓛(R𝓔)^nat + 𝓛δE^det + E^*` of eq:rgnl-full-step (l.12651–12653);
its proof (l.12850–12855) takes the three terms from prop:rg-activity-contraction,
eq:rgnl-reblocked-determinant and prop:rgnl-scaled-correction. This file states that sentence on
the PAIR spaces `K_k^x` (`chamberRealActivitySpace`), with the pair norm `‖·‖^x`, at every level
`k ≥ 1`:

* `exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace`: for real `𝓔 ∈ K_k^x` and
  real `m` in `Ball_k(4)`, the sum of the three terms, restricted to `R̃_{k+1} × 𝔛_{k+1}`, is the
  family of a member of `K_{k+1}^x` whose norm obeys eq:rgnl-activity-step-bound. The contraction
  part is the printed pair statement `chamberContraction_mem_chamberActivitySpace`
  (prop:rg-activity-contraction on the pair spaces, l.10013–10039): no statement read at one
  connection is used.
  The determinant part uses lane C9-B's
  `exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_mem_chamberActivitySpace`
  inside the proof (no determinant premise; it is on the carrier's cornered convention of
  `chamberDeterminantTerm`); the fixed charge condition `8 c_rb L³ C_d M³ e^{2ε} ≤ 1`
  (l.12689–12691) is a hypothesis, as in the print. The correction part is
  `exists_restrictFamily_chamberScaledCorrection_mem_chamberActivitySpace`.

## References

* QED3.tex (31a47c5): §RG prop:rg-activity-contraction; §RGNL thm:rgnl-current-step,
  prop:rgnl-scaled-correction, eq:rgnl-reblocked-determinant.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer OddCover SimpleGraph

section PairStep

/-- Weaker than the print: at ONE decay rate `κ_d` (that of the pair correction), not at every
rate of l.10016–10019; existential `γ_d`, `a'`, threshold on `M` and ceiling; the mass and vacuum
lines (l.12721–12722) are not restated.

**The "Moreover" of thm:rgnl-current-step in pair form at every level `k ≥ 1`** (QED3.tex
31a47c5 l.12717–12720, proof l.12850–12855): with the fixed parameters of
`exists_chargeCeiling_restrictFamily_chamberSingleStepActivity_mem_chamberSingleActivitySpace`
(`0 < ρ ≤ 1`; odd `L ≥ 4^8` with `L^{1/8-3/400} ≥ 2400`; `0 ≤ α < 1`; `0 < αh < 1`; the
reflection eigenbasis), there are a rate `κ_d` of the window; for every `0 < ε ≤ 1/200` with
`1 - ε < α`, FBM1's constants `γ_d > 0`, `a' ≥ 0`; for every large `M = L^j` one ceiling `ē`;
for every charge `0 < q ≤ ē`, every `C^F ≥ 32 a' e^{27(κ_d+2)}`, `C_P^{ph}`, `γ_w ≥ 0` with the
fixed charge condition `8 c_rb L³ C_d M³ q^{2ε} ≤ 1` (l.12689–12691), every level `k ≥ 1`, odd
`K' ≥ 13 L` with `M (-log q)² ≤ L M K'`, bare mass `0 ≤ m₀ ≤ L^{-k}`, box radius
`p₀ ≤ q^{-ε/4}`, antiperiodic character and generator orders, and every real `𝓔 ∈ K_k^{x,ℂ}`
(`IsRealFamily` for `ϰ = γ₅ (i γ₁)`) with `‖𝓔‖_k^x ≤ 4 q^{1/4-7ε}` and real `|m| ≤ 4 q^{3/4-8ε}`:
the family `𝓛(R𝓔)^nat + 𝓛δE^det + E^*(m, 𝓔)` restricted to `R̃_{k+1} × 𝔛_{k+1}` is the family
of an element of `K_{k+1}^x` of norm at most
`c_fl L^{-1/4+2ε} ‖𝓔‖_k^x + (L^{1/2} q)^{1/4-2ε} + q^{1/4-6ε}` (`c_fl = 61 c_sz c₀`,
eq:rg-contraction-norm). -/
theorem exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE) :
    ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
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
  obtain ⟨κd, hκd1, hκd2, HE⟩ :=
    exists_restrictFamily_chamberScaledCorrection_mem_chamberActivitySpace
      ![6, 6 * √2, 6 * √2, 6] ρ sum_smul_bondDirection_standard hρ standardWeights_pos
      (by rw [show (Fin.last (2 + 1) : Fin 4) = 3 from rfl]; norm_num)
      (abs_le.2 ⟨by linarith, hρ1⟩) L hL hL8 hα0 hα1 hα0 hα1 bE hbE
  have hd0 : 0 ≤ decay₀ := decay₀_nonneg
  have hκ0 : decay₀ ≤ κd := by linarith
  have hκL : κd ≤ L * (κd - decay₀ - 1) := by
    have h : (L : ℝ) * (κd - 6 * decay₀ - 4) ≤ L * (κd - decay₀ - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  refine ⟨κd, hκd1, hκd2, fun ε hε hεbar hα ↦ ?_⟩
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

end PairStep

end AbelianGauge
