/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairWindow
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroStepActivity

/-!
# eq:rgfl-activity-bound along the pair trajectory

prop:rgfl-continuation (QED3.tex 31a47c5 l.13602–13634) bounds the pair activities `𝓔_j` of the
trajectory by the induction of l.13617–13625 on the normalized size bound of the step. The
induction is `norm_chamberFlowPairActivity_le_of_window` (ChamberFlowPairStep), a REDUCTION on the
window line of the pair step at every level below the stop. This file discharges that premise:

* `chamberFlowPairStepZero_eq_castSide_of_mem`: on `|m| ≤ 4 w_0^m` the level-zero pair step map is
  the member of the printed level-zero family moved to level `1` (REDUCTION on the membership);
* `exists_chargeCeiling_chamberFlowPairStepZero_window_of_rate`: the window line at level zero
  (l.13587–13588, `E = 0`), a theorem at every rate from the level-zero pair step
  `exists_chargeCeiling_levelZeroStepActivity_mem_chamberRealActivitySpace` (LevelZeroStepActivity);
* `exists_chargeCeiling_norm_chamberFlowPairActivity_le_of_rate`: eq:rgfl-activity-bound
  (l.13605–13610) without its first inequality along the pair trajectory, for every mass sequence
  in the mass window, at every level up to the stop `k_*` and every rate of the window: a theorem.

No carrier statement is edited.

## References

* QED3.tex (31a47c5): §RGFL eq:rgfl-window-estimates (l.13552–13588), prop:rgfl-continuation
  (l.13602–13634), prop:rgfl-scales (l.13403–13431); §RGNL thm:rgnl-current-step (l.12695–12741).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

open scoped ENNReal

namespace AbelianGauge

open Extraction Polymer

section Ball

variable (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (mbar p0 : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]

omit [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] in
open Classical in
/-- **On `|m| ≤ 4 w_0^m` the level-zero pair step map is the member of the printed level-zero
family** (REDUCTION on the membership `hF`, named first; QED3.tex 31a47c5 eq:rgfl-slot-recursion at
`j = 0` with `𝓔_0 = 0`, l.13524, l.13536–13540, the level-zero outgoing activity
`𝓔⁺ = 𝓛δE_0^det + E_0^*(m, 0)`, l.12730–12733). PREMISE `hF`: `F` is a member of `K_1^x` at the
step's output torus whose family is `𝓛δE_0^det + E_0^*(μ, ·)` restricted to the level-`1` connection
domain — a theorem below the charge ceiling
(`exists_chargeCeiling_levelZeroStepActivity_mem_chamberRealActivitySpace`). Under the
non-degenerate level data `h` and `|μ| ≤ 4 e_0^{3/4-8ε}`, the truncated map
`chamberFlowPairStepZero` is `F` moved to level `1` (`castSide`). The pair copy of
`chamberFlowStepZero_eq_castSide_of_mem`. -/
theorem chamberFlowPairStepZero_eq_castSide_of_mem
    (μ : ℝ)
    (h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1))) :
    haveI hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
      ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
        (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
          (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
        (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact Real.sqrt_pos.2 (by norm_num)
        · exact activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
        (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
        ∀ F : chamberRealActivitySpace (L * L ^ 0)
          (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (chamberFlowSide L m T K 0)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α κ
          ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
          F.1.1 = restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ 0)
            (L ^ m * chamberFlowSide L m T K 0) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 3 * ε)))
            (fun Y ζ ↦ reblockFamily (connectedPolymers (L * chamberFlowSide L m T K 0))
                (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T K 0)))
                (chamberLegScaling (show L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
                    L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) by ring)
                  (show L ^ 0 * L ^ m ≤ L * L ^ 0 * L ^ m by
                    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0))
                (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0))) (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                  (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                    (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
                    (Real.exp (-depthLogCharge L vK K))
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ)) Y ζ +
              levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                  (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                (Real.exp (-depthLogCharge L vK K)) α
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ : ℂ)
                (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
                (depthLogCharge L vK K ^ p0)
                (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                    (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                  activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                    (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0)) Y ζ) →
      |μ| ≤ 4 * Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
      chamberFlowPairStepZero ρ L m T K vK ε α κ bE mbar p0 μ =
      chamberRealActivitySpace.castSide (by ring)
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K = K - (0 + 1) + 1 := by omega
          rw [show depthLogCharge L vK K = depthLogCharge L vK (K - (0 + 1) + 1) by rw [← hs],
            ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (0 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        F := by
  intro F hF hμ
  unfold chamberFlowPairStepZero
  refine (dite_eq_left h).trans ?_
  exact dite_and_exists_choose_eq _ 0 hμ hF
    (fun F' hF' ↦ Subtype.ext (Subtype.ext (hF'.trans hF.symm)))

end Ball

section EveryRate

open Classical in
/-- WEAKER than the print, said first: the existential frame (for each rate `κ_d` and each `ε`, an
existential threshold on the exponent `m` of the cube side `L^m`, and for each `p₀` one existential
charge ceiling `ē`, asked of `e_0`; that the print's ceiling implies it is not shown); the volume
condition at level zero and `m̄ > 0` are hypotheses; only the size line is stated (l.13574); the
level-zero step uses lane C9-B's determinant fold at `k = 0` inside the proof (through
`exists_chargeCeiling_levelZeroStepActivity_mem_chamberRealActivitySpace`), on the carrier's
cornered convention of `chamberDeterminantTerm`. The rate is NOT a weakening: every rate of the
window.

ORDER OF THE BINDERS: the rate `κ_d` first (every rate of the window, exactly
`7 κ₀ + 7 ≤ κ_d ≤ L (κ_d - 6 κ₀ - 4) - 1`), then `ε`, then the threshold on `m` (eventually), then
`p₀`, then the ceiling `ē`, then the data `T, K, v_K, m̄`, then the incoming point `(ν, 𝓔)`.
FBM1's constants, `C^F = 32 a' e^{27(κ_d+2)}` and `C_P^{ph} = γ_w = 0` are chosen inside the proof
(after the rate); the fixed charge condition (l.12689–12691) is a condition on the ceiling.

**The window line of the pair step at level zero, at EVERY decay rate** (QED3.tex 31a47c5
eq:rgfl-window-estimates l.13566–13568 in the pair norm, l.13574, "These arguments include `j = 0`
with `E = Ẽ = 0`, using the chamber case of thm:rgnl-current-step", l.13587–13588): for every rate
`κ_d` of the window (l.10016–10019), every `0 < ε ≤ 1/200`, every large `m` and every `p₀` there is
a charge ceiling `ē > 0` such that, for all `T, K, v_K, m̄ > 0` with `e_0 = exp(-v̂_K) ≤ ē` and the
volume condition at level zero, every real `|ν| ≤ w_0^m` (and the zero activity of level `0`)
satisfies `‖Φ_0^x(ν, 0)‖ / w_1^E ≤ 0 / 16 + 2 e_1^ε` — the premise of
`norm_chamberFlowPairActivity_le_of_window` at `i = 0`. Proof: at degenerate level data the map is
`0`; otherwise the level-zero pair step gives the member of `𝓛δE_0^det + E_0^*(ν, ·)` with norm at
most `(L^{1/2} e_0)^{1/4-2ε} + e_0^{1/4-6ε}` (the box radius `(-log e_0)^{p₀} = v̂_K^{p₀}`,
`Real.log_exp`), the ball identity `chamberFlowPairStepZero_eq_castSide_of_mem`, `castSide` an
isometry, `e_1 = L^{1/2} e_0` (l.13340) and `toReal_le_window_of_le_contraction_add` with no linear
term (`e_1 ≤ 1` from the ceiling).

HYPOTHESIS ON `L`, named: `4 ^ 8 ≤ L`, beside the print's odd `L ≥ 13` (l.13358) with
`c_fl L^{-3/8+6/200} ≤ 1/16` and `L^{-5/8} ≤ 1/4` (l.13377–13378): that the print's conditions
imply it is not shown. -/
theorem exists_chargeCeiling_chamberFlowPairStepZero_window_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (T K : ℕ) (vK mbar : ℝ), 0 < mbar →
      Real.exp (-depthLogCharge L vK K) ≤ ē →
      ((L ^ m : ℕ) : ℝ) * (-Real.log (Real.exp (-depthLogCharge L vK K))) ^ 2 ≤
        ((L * (L ^ m * chamberFlowSide L m T K 0) : ℕ) : ℝ) →
      ∀ (ν : ℝ) (𝓔 : chamberFlowPairSpace L m T K vK ε α κd 0),
      |ν| ≤ Real.exp (-depthLogCharge L vK (K - 0)) ^ (3 / 4 - 8 * ε) →
      ‖𝓔‖ ≤ Real.exp (-depthLogCharge L vK (K - 0)) ^ (1 / 4 - 7 * ε) →
      ‖chamberFlowPairStep ρ L m T K vK ε α κd bE mbar p0 0 ν 𝓔‖ /
          Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (1 / 4 - 7 * ε) ≤
        ‖𝓔‖ / Real.exp (-depthLogCharge L vK (K - 0)) ^ (1 / 4 - 7 * ε) / 16 +
          2 * Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ ε := by
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1.le
  have hL0' : (0 : ℝ) < L := by linarith
  intro κd hκd1 hκd2 ε hε hεbar
  obtain ⟨γd, -, a', -, -, H⟩ :=
    exists_chargeCeiling_levelZeroStepActivity_mem_chamberRealActivitySpace ρ hρ hρ1 hκd1 L hL hL5
      hκd2 hα0 hα1 hbE hε hεbar (αh := 1 / 2) (by norm_num) (by norm_num)
  refine (Filter.eventually_map.1 H).mono fun m hm p0 ↦ ?_
  obtain ⟨ē₁, hē₁, H₁⟩ := @hm ⟨pow_ne_zero m (NeZero.ne L)⟩ p0
  obtain ⟨ē₂, hē₂, H₂⟩ :=
    exists_chargeCeiling_fixedChargeCondition (32 * a' * Real.exp (27 * (κd + 2))) hε L (L ^ m)
  have hē₄ : 0 < (L : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hL0' _
  refine ⟨min (min ē₁ ē₂) ((L : ℝ) ^ (-(1 / 2 : ℝ))), lt_min (lt_min hē₁ hē₂) hē₄,
    fun T K vK mbar hmbar hq hvol ν 𝓔 hν h𝓔 ↦ ?_⟩
  have hw0' : 0 < Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (1 / 4 - 7 * ε) :=
    Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hE0 : ‖𝓔‖ = 0 := by
    rw [chamberFlowPairSpace.eq_zero_of_level_zero L m T K vK ε α κd 𝓔, norm_zero]
  by_cases h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1))
  swap
  · have h0 : chamberFlowPairStep ρ L m T K vK ε α κd bE mbar p0 0 ν 𝓔 = 0 := by
      change chamberFlowPairStepZero ρ L m T K vK ε α κd bE mbar p0 ν = 0
      unfold chamberFlowPairStepZero
      exact dite_eq_right_of_eq_false (eq_false h)
    rw [h0, norm_zero, zero_div]
    positivity
  have hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
  have he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
  have hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
    ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
  have hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
      (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
    ⟨fun g ↦ by
      rcases ofLex g with _ | b
      · exact Real.sqrt_pos.2 (by norm_num)
      · exact activityLegWeight_pos hw₁ hw₂ _⟩
  have hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
      (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
        Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
          (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
    fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.2 (NeZero.pos L)) _) he)
  have hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
  have hq₁ : Real.exp (-depthLogCharge L vK K) ≤ ē₁ :=
    hq.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hq₂ : Real.exp (-depthLogCharge L vK K) ≤ ē₂ :=
    hq.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hq₄ : Real.exp (-depthLogCharge L vK K) ≤ (L : ℝ) ^ (-(1 / 2 : ℝ)) :=
    hq.trans (min_le_right _ _)
  have h13 : 13 ≤ chamberFlowSide L m T K 0 := by
    unfold chamberFlowSide
    exact le_trans hL13 ((le_self_pow (by omega : 1 ≤ L) (by norm_num : (2 : ℕ) ≠ 0)).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have hm1 : depthMass L mbar K ≤ 1 :=
    (depthMass_le_one_div_pow_of_succ_le hL1 hmbar (j := 0) h.2.2.1).trans
      (div_le_one_of_le₀ (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (NeZero.pos L))) (by positivity))
  have hpl : Fact (0 < (-Real.log (Real.exp (-depthLogCharge L vK K))) ^ p0) :=
    ⟨by rw [Real.log_exp, neg_neg]; exact Real.rpow_pos_of_pos h.2.1 _⟩
  have hν' : |ν| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) := hν
  have hν4 : |ν| ≤ 4 * Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) :=
    hν'.trans (le_mul_of_one_le_left (Real.rpow_nonneg he.le _) (by norm_num))
  have hν8 : ‖(ν : ℂ)‖ ≤ 8 * Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hν'.trans (le_mul_of_one_le_left (Real.rpow_nonneg he.le _) (by norm_num))
  obtain ⟨F, hFmem, hFeq, hFn⟩ := H₁ (Real.exp (-depthLogCharge L vK K)) he hq₁
    (32 * a' * Real.exp (27 * (κd + 2))) 0 0 le_rfl le_rfl (H₂ _ he hq₂)
    (chamberFlowSide L m T K 0) (depthMass L mbar K) (depthMass_pos hL1 hmbar K).le hm1 h13
    hL.pow hvol α hα0 (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
    (fun _ ↦ exp_I_mul_ofReal_mul_ofReal_pi_div he.ne') (ν : ℂ) hν8 (Complex.conj_ofReal ν)
    (fun _ ↦ mem_connectedPolymers) (fun _ ↦ mem_connectedPolymers)
    (fun _ ↦ mem_connectedPolymers) (fun _ ↦ mem_connectedPolymers)
    (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
      activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
    (fun _ ↦ rfl)
    (chamberLegScaling (show L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
        L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) by ring)
      (show L ^ 0 * L ^ m ≤ L * L ^ 0 * L ^ m by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
  simp only [Real.log_exp, neg_neg] at hFeq
  have hball := chamberFlowPairStepZero_eq_castSide_of_mem ρ L m T K vK ε α κd bE mbar p0 ν h
    ⟨F, hFmem⟩ hFeq hν4
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K) :=
    mul_pos (Real.rpow_pos_of_pos hL0' _) he
  have hn : ‖chamberFlowPairStep ρ L m T K vK ε α κd bE mbar p0 0 ν 𝓔‖ = _ :=
    ((congrArg norm hball).trans (chamberRealActivitySpace.norm_castSide _ _ _ _ _)).trans
      (chamberRealActivitySpace.norm_eq_activityNorm he' ⟨F, hFmem⟩)
  have hLq : (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K) ≤ 1 := by
    calc (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)
        ≤ (L : ℝ) ^ (1 / 2 : ℝ) * (L : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hq₄ (Real.rpow_nonneg hL0'.le _)
      _ = 1 := by rw [← Real.rpow_add hL0', add_neg_cancel, Real.rpow_zero]
  have hrun : (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K) =
      Real.exp (-depthLogCharge L vK (K - (0 + 1))) := by
    have hs : K = K - (0 + 1) + 1 := by omega
    rw [show depthLogCharge L vK K = depthLogCharge L vK (K - (0 + 1) + 1) by rw [← hs],
      ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (0 + 1)),
      Real.sqrt_eq_rpow, mul_comm]
  have hwin := toReal_le_window_of_le_contraction_add (c := 0) (aE := 0) he hL1' hLq hε.le
    (by linarith) le_rfl (by norm_num) ENNReal.zero_ne_top (hFn.trans le_add_self)
  rw [ENNReal.toReal_zero, zero_div, zero_div, zero_add] at hwin
  rw [div_le_iff₀ hw0', hn, hE0, zero_div, zero_div, zero_add, ← hrun]
  exact hwin.trans_eq (by ring)

/-- Label RV133-y. eq:rgfl-activity-bound WITHOUT ITS FIRST INEQUALITY, APPLIED. QED3.tex 31a47c5
l.13606–13610: ‖𝓔_j‖^x ≤ (32/15)e_j^ε w_j^E ≤ 4e_j^{1/4−6ε} ≤ w_j^E at every j ≤ k_*, for
chamberFlowPairActivity μ at every μ in the mass window below the stop: the reduction of label
RV130-ad with its premise discharged at level zero and at the levels k ≥ 1. With label RV133-w the
bound is on the printed activities. Frame, hypotheses and binder order as label RV133-w.

WEAKER than the print, said first: the first inequality `‖E_j‖_j ≤ ‖𝓔_j‖_j^x` of
eq:rgfl-activity-bound (the identification `E_j = 𝓔_j|₀`, l.13611–13612) is not stated; the
existential frame (for each rate `κ_d` and each `ε`, an existential threshold on the exponent `m`
of the cube side `L^m`, and for each `p₀` one existential charge ceiling `ē`, asked of the charge
`e_{k_*}` at the stop: that the print's `e √h ≤ ē₁ ≤ ē₀`, l.13380, l.13415, implies `e_{k_*} ≤ ē` is
not shown); the hypotheses of prop:rgfl-scales at `v_K` and the parameter choice
`c_fl L^{-3/8+6/200} ≤ 1/16` (l.13377) are hypotheses; the steps use lane C9-B's
determinant theorems inside the proofs, on the carrier's cornered convention of
`chamberDeterminantTerm`.
GENERALISATION: the activities are those of the pair trajectory at a GIVEN mass sequence `μ`
(`chamberFlowPairActivity`), for EVERY `μ` with `|μ_i| ≤ w_i^m` below the stop (the print's
hypothesis on the recursively produced masses, l.13603–13604): the produced masses are one such
`μ`. The rate is NOT a weakening: every rate of the window.

ORDER OF THE BINDERS: the rate `κ_d` first (every rate of the window, exactly
`7 κ₀ + 7 ≤ κ_d ≤ L (κ_d - 6 κ₀ - 4) - 1`), then `ε`, then the threshold on `m` (eventually), then
`p₀`, then the ceiling `ē` (after the rate, `ε`, `m` and `p₀`), then the data `r, T, K, v_K, m̄`
with their hypotheses, then the mass sequence `μ` (the trajectory) and the level `j`. The ceiling
comes before the trajectory.

**eq:rgfl-activity-bound along the pair trajectory, at EVERY decay rate** (QED3.tex 31a47c5
prop:rgfl-continuation l.13602–13610, proof l.13617–13625): for every rate `κ_d` of the window
(l.10016–10019), every `0 < ε ≤ 1/200` with `1 - ε < α`, every large `m` and every `p₀` there is a
charge ceiling `ē > 0` such that, for all `r, T, K, v_K, m̄` with the hypotheses of
prop:rgfl-scales (`v_K ≥ 1`, `r ≥ 2`, the scale condition, `v_K^r > 31 L + 16`, `𝔫_0 ≤ 0`,
`s_* < K`), `m̄ > 0` and the charge at the stop `e_{k_*} ≤ ē`, and every mass sequence `μ` with
`|μ_i| ≤ w_i^m = e_i^{3/4-8ε}` for `i < k_*`, the pair activities `𝓔_j` of the trajectory satisfy
`‖𝓔_j‖ ≤ (32/15) e_j^ε w_j^E ≤ 4 e_j^{1/4-6ε} ≤ w_j^E` at every level `j ≤ k_*`. A THEOREM: the
REDUCTION `norm_chamberFlowPairActivity_le_of_window` (not edited) with its premise discharged —
at `i = 0` by `exists_chargeCeiling_chamberFlowPairStepZero_window_of_rate`, at `i ≥ 1` by
`exists_chargeCeiling_chamberFlowPairStep_window_of_rate`; the per-level volume conditions below
the stop (`natCast_pow_mul_sq_neg_log_le_of_lt_stopLevel`, `sq_depthLogCharge_le_unitSide` at
level zero), `e_i ≤ e_{k_*}` (`exp_neg_depthLogCharge_le_of_le_stopLevel`), `k_* ≤ K`
(`stopLevel_eq`) and `4 e_i^ε ≤ 1` (l.13597–13600, from the ceiling).

HYPOTHESES ON `L`, named: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)`, beside the print's odd
`L ≥ 13` (l.13358) with `c_fl L^{-3/8+6/200} ≤ 1/16` and `L^{-5/8} ≤ 1/4` (l.13377–13378): they
follow from the print's condition `c_fl L^{−3/8+6/200} ≤ 1/16` (l.13377)
(`four_pow_le_and_le_rpow_of_flowParameter`). `1 - ε < α` at the levels `≥ 1`,
beside `1 - ε̄ < α < 1` with `ε̄ = 1/200` (l.20874, l.20879) and `0 < ε ≤ 1/200` (l.13374): not
decided against the print. -/
theorem exists_chargeCeiling_norm_chamberFlowPairActivity_le_of_rate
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
      ∀ j ≤ stopLevel L m r T K vK,
        ‖chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ j‖ ≤
            32 / 15 * Real.exp (-depthLogCharge L vK (K - j)) ^ ε *
              Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) ∧
          32 / 15 * Real.exp (-depthLogCharge L vK (K - j)) ^ ε *
              Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) ≤
            4 * Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε) ∧
          4 * Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε) ≤
            Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) := by
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards [exists_chargeCeiling_chamberFlowPairStep_window_of_rate hρ hρ1 L hL hL8
      hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα,
    exists_chargeCeiling_chamberFlowPairStepZero_window_of_rate hρ hρ1 L hL hL8 hα0 hα1 bE hbE
      κd hκd1 hκd2 ε hε hεbar] with m H1 H0
  intro p0
  obtain ⟨ē₁, hē₁, H₁⟩ := H1 p0
  obtain ⟨ē₀, hē₀, H₀⟩ := H0 p0
  have hē₅ : 0 < (1 / 4 : ℝ) ^ (1 / ε) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨min (min ē₁ ē₀) ((1 / 4 : ℝ) ^ (1 / ε)), lt_min (lt_min hē₁ hē₀) hē₅,
    fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop μ hμ ↦ ?_⟩
  have hvK0 : 0 < vK := zero_lt_one.trans_le hvK
  have htK : stopLevel L m r T K vK ≤ K := by
    rw [(stopLevel_eq hL1 hvK0 hscale hT hK).1]
    omega
  have hle : ∀ i ≤ stopLevel L m r T K vK, Real.exp (-depthLogCharge L vK (K - i)) ≤
      min (min ē₁ ē₀) ((1 / 4 : ℝ) ^ (1 / ε)) := fun i hi ↦
    (exp_neg_depthLogCharge_le_of_le_stopLevel hL1.le hi).trans hstop
  have hvol0 : ((L ^ m : ℕ) : ℝ) * (-Real.log (Real.exp (-depthLogCharge L vK K))) ^ 2 ≤
      ((L * (L ^ m * chamberFlowSide L m T K 0) : ℕ) : ℝ) := by
    have hv := sq_depthLogCharge_le_unitSide hL13 hvK hr hscale h31 hT (s := K) hK.le
    rw [Real.log_exp, neg_neg]
    have hM : (0 : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ((L ^ m : ℕ) : ℝ) * depthLogCharge L vK K ^ 2
        ≤ ((L ^ m : ℕ) : ℝ) * ((L : ℝ) * (L : ℝ) ^ (T + K - m - 1)) :=
          mul_le_mul_of_nonneg_left hv hM
      _ = ((L * (L ^ m * chamberFlowSide L m T K 0) : ℕ) : ℝ) := by
          unfold chamberFlowSide
          rw [Nat.sub_zero]
          push_cast
          ring
  refine norm_chamberFlowPairActivity_le_of_window ρ L m T K vK ε α κd bE mbar p0 μ htK hε.le
    ?_ hμ ?_
  · intro i hi ν 𝓔 hν h𝓔
    rcases i with _ | j
    · exact H₀ T K vK mbar hmbar
        ((hle 0 (Nat.zero_le _)).trans ((min_le_left _ _).trans (min_le_right _ _))) hvol0
        ν 𝓔 hν h𝓔
    · exact H₁ T K vK mbar j hmbar
        ((hle (j + 1) hi.le).trans ((min_le_left _ _).trans (min_le_left _ _)))
        (natCast_pow_mul_sq_neg_log_le_of_lt_stopLevel hL13 hvK hr hscale h31 hT hK hi) ν 𝓔 hν h𝓔
  · intro i hi
    have h1 : Real.exp (-depthLogCharge L vK (K - i)) ^ ε ≤ ((1 / 4 : ℝ) ^ (1 / ε)) ^ ε :=
      Real.rpow_le_rpow (Real.exp_pos _).le ((hle i hi).trans (min_le_right _ _)) hε.le
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at h1
    linarith

end EveryRate

end AbelianGauge
