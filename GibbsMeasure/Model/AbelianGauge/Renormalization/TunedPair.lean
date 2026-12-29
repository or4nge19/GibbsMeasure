/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowLevels
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SingleStepActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroStepActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Tuning

/-!
# The tuned pair `P_N(e)` of the flow on the top torus

QED3.tex 31a47c5 l.13738–13747: "For `N ≥ N_min(R_top, e)` define `P_N(e) = (m_{0,N}(e),
ε^v_{0,N}(e))` to be the pair constructed in the proof of `thm:rgfl-terminal-zero-pair` on the
prescribed side `R_top(e)` … For lower cutoffs set `m_{0,N}(e) = 0`." The proof (l.13669–13708)
constructs it as the fixed point of eq:rgfl-fixed-point-map on the levels `j ≤ t = k_*` with the
actual maps; the carrier has that fixed point over abstract maps (`tunedBarePair`, Tuning). This
file instantiates it at the level family `chamberFlowSpace` and the actual step:

* `chamberFlowStepSucc`, `chamberFlowStepZero`, `chamberFlowStep`: `Φ_j` of
  eq:rgfl-activity-recursion (l.13533–13535) — at `j ≥ 1` the one-connection step activity
  `chamberSingleStepActivity` of `(m, E)`, at `j = 0` the level-zero one-connection activity
  `𝓛E_0^det + E_0^*(m, 0)|₀` (the family of `LevelZeroStepActivity`), restricted to the next gauge
  domain and moved to the next level by `castSide`. **Definitional choice** (route note F5 (a)):
  the print defines `Φ_j` only for real data in the unit ball (l.13555–13556) and the step puts
  its output in `K_{j+1}` there (the "Moreover" sentence, l.12717); here `Φ_j(m, E)` is that output
  when `(m, E)` is in the ball and the output lies in `K_{j+1}`, and `0` otherwise (also `0` when
  the level data are degenerate: `L ≤ 1`, `v ≤ 0`, or no next level below the stop). The window
  estimates are used only on the ball, where `Φ_j` is the printed map once its
  output is in `K_{j+1}` (owed when this file was written; since a theorem in an existential
  frame, `exists_chargeCeiling_chamberFlowStep_eq_castSide_of_rate`, TunedPairFixedPoint);
* `chamberFlowMass`, `chamberFlowVacuum`: the extractions `m(E)`, `ε_v(E)` (real parts of
  `chamberMassExtraction`, `chamberVacuumExtraction`; zero at level `0`), and the box energies
  `δε_j⁰ = sliceBoxEnergy … p_{0,j}`, `p_{0,j} = v_j^{p₀}` (l.13354, the frozen step typing's);
* `chamberTunedFlowPair`: `tunedBarePair` at these data, the weights `w_j^m = e_j^{3/4-8ε}`,
  `w_j^E = e_j^{1/4-7ε}` (l.13517–13519), on the levels `j ≤ t`;
* `chamberTunedPair`: `P_N(e)` on the top side `R_top = h M r_K` (l.13384, `T = m + i_0`,
  `K = N + log_L h`, `v_K = -log(e √h)`, `t = k_*(R_top)`), for `N ≥ N_min` (`K ≥ 3`, l.13456);
  `(0, 0)` below (the print sets the mass to `0` there and assigns no vacuum: the vacuum `0` is a
  recorded choice).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer

section Step

variable (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (mbar p0 : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]

open Classical in
/-- **Label RV115-b.** DEFINITIONAL CHOICE. QED3.tex 31a47c5 l.13552–13556 (Φ_j, defined for real
data in the unit ball), level zero l.12730–12733: chamberFlowStep j μ E is the printed
one-connection output when (i) the level data are non-degenerate (1 < L, v_j > 0, j+1 ≤ K, m+2 ≤
T+(K−(j+1))), (ii) |μ| ≤ e_j^{3/4−8ε} and ‖E‖ ≤ e_j^{1/4−7ε}, and (iii) that output, restricted to
R̃_{j+1}, is the family of a member of K_{j+1}; it is 0 otherwise. The print makes none of these
choices. (i) holds below the stop under the hypotheses of prop:rgfl-scales. (iii) is the 'Moreover'
membership (l.12717) in one-connection form; it was OWED when this label was written (2026-11-16)
and is since a theorem in an existential frame, at every point of the unit ball below the stop:
exists_chargeCeiling_chamberFlowStep_eq_castSide_of_rate (TunedPairFixedPoint.lean). Outside that
frame a statement about chamberFlowStep is a statement about the truncated map; the zero map
satisfies the size and Lipschitz lines of eq:rgfl-window-estimates.

**`Φ_k` at a level `k = j + 1 ≥ 1`** (QED3.tex 31a47c5 eq:rgfl-activity-recursion
l.13533–13535, l.13552–13556): for `(μ, E)` in the unit ball (`|μ| ≤ e_k^{3/4-8ε}`,
`‖E‖ ≤ e_k^{1/4-7ε}`) whose one-connection step activity `chamberSingleStepActivity` at the level
data (mesh `L^k`, cube side `M = L^m`, block side `K'_k`, charge `e_k = exp(-v̂_{K-k})`, the
antiperiodic character `α_χ = π/e_k`, bare unit-mesh mass `m̄ h L^{-K}`, box radius
`p_{0,k} = v_k^{p₀}`), restricted to the next gauge domain, is a member of `K_{k+1}` (at the step's
output torus), that member moved to level `k + 1` (`castSide`); `0` otherwise (the definitional
choice of the module docstring). -/
def chamberFlowStepSucc (j : ℕ) (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κ (j + 1)) :
    chamberFlowSpace L m T K vK ε α κ (j + 1 + 1) :=
  if h : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
      m + 2 ≤ T + (K - (j + 1 + 1)) then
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
    haveI hd : DecidablePred fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦
        S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
    have hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    have hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε (j + 1)
    if h' : (|μ| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) ∧
        ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε)) ∧
        ∃ F : chamberRealSingleActivitySpace (L * L ^ (j + 1))
          (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (chamberFlowSide L m T K (j + 1))
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κ
          ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
          F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3))
            (chamberSingleStepActivity ρ L α bE (L ^ m) (j + 1) (chamberFlowSide L m T K (j + 1))
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
              (depthLogCharge L vK (K - (j + 1)) ^ p0) μ E.1.1) then
      chamberRealSingleActivitySpace.castSide (pow_succ' L (j + 1)).symm
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K - (j + 1) = K - (j + 1 + 1) + 1 := by omega
          rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        h'.2.choose
    else 0
  else 0

open Classical in
/-- **Label RV115-b.** DEFINITIONAL CHOICE. QED3.tex 31a47c5 l.13552–13556 (Φ_j, defined for real
data in the unit ball), level zero l.12730–12733: chamberFlowStep j μ E is the printed
one-connection output when (i) the level data are non-degenerate (1 < L, v_j > 0, j+1 ≤ K, m+2 ≤
T+(K−(j+1))), (ii) |μ| ≤ e_j^{3/4−8ε} and ‖E‖ ≤ e_j^{1/4−7ε}, and (iii) that output, restricted to
R̃_{j+1}, is the family of a member of K_{j+1}; it is 0 otherwise. The print makes none of these
choices. (i) holds below the stop under the hypotheses of prop:rgfl-scales. (iii) is the 'Moreover'
membership (l.12717) in one-connection form; it was OWED when this label was written (2026-11-16)
and is since a theorem in an existential frame, at every point of the unit ball below the stop:
exists_chargeCeiling_chamberFlowStep_eq_castSide_of_rate (TunedPairFixedPoint.lean). Outside that
frame a statement about chamberFlowStep is a statement about the truncated map; the zero map
satisfies the size and Lipschitz lines of eq:rgfl-window-estimates.

**`Φ_0(m, 0)` at level zero** (QED3.tex 31a47c5 eq:rgfl-activity-recursion at `j = 0`,
l.13533–13535 with `E_0 = 0`; the level-zero outgoing activity `𝓔⁺ = 𝓛δE_0^det + E_0^*(m, 0)`,
l.12730–12733, read at `𝒞 = 0`): for `|μ| ≤ e_0^{3/4-8ε}`, when the one-connection family
`𝒜 ↦ 𝓛E_0^det(Y, 𝒜) + E_0^*(Y; 𝒜, 0)` (the family of
`exists_chargeCeiling_levelZeroStepActivity_zero_mem_chamberRealSingleActivitySpace`, at the level
data: charge `e_0 = exp(-v̂_K)`, bare mass `m̄ h L^{-K}`, character `π/e_0`, box radius `v_0^{p₀}`,
leg weights `(e_0^{-1/4}/4, e_0^{-1/4+ε}/4)`, all polymer sets the connected polymers), restricted
to the level-`1` gauge domain, is a member of `K_1`, that member moved to level `1`; `0` otherwise
(the definitional choice of the module docstring). -/
def chamberFlowStepZero (μ : ℝ) : chamberFlowSpace L m T K vK ε α κ (0 + 1) :=
  if h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1)) then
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
    if h' : |μ| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) ∧
        ∃ F : chamberRealSingleActivitySpace (L * L ^ 0)
          (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (chamberFlowSide L m T K 0)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α κ
          ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
          F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0)
            (L ^ m * chamberFlowSide L m T K 0) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε 3))
            (fun Y A ↦ reblockFamily (connectedPolymers (L * chamberFlowSide L m T K 0))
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
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ)) Y (A, 0) +
              levelZeroSingleScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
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
                (connectedPolymers (L * chamberFlowSide L m T K 0)) Y A) then
      chamberRealSingleActivitySpace.castSide (by ring)
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K = K - (0 + 1) + 1 := by omega
          rw [show depthLogCharge L vK K = depthLogCharge L vK (K - (0 + 1) + 1) by rw [← hs],
            ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (0 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        h'.2.choose
    else 0
  else 0

/-- **Label RV115-b.** DEFINITIONAL CHOICE. QED3.tex 31a47c5 l.13552–13556 (Φ_j, defined for real
data in the unit ball), level zero l.12730–12733: chamberFlowStep j μ E is the printed
one-connection output when (i) the level data are non-degenerate (1 < L, v_j > 0, j+1 ≤ K, m+2 ≤
T+(K−(j+1))), (ii) |μ| ≤ e_j^{3/4−8ε} and ‖E‖ ≤ e_j^{1/4−7ε}, and (iii) that output, restricted to
R̃_{j+1}, is the family of a member of K_{j+1}; it is 0 otherwise. The print makes none of these
choices. (i) holds below the stop under the hypotheses of prop:rgfl-scales. (iii) is the 'Moreover'
membership (l.12717) in one-connection form; it was OWED when this label was written (2026-11-16)
and is since a theorem in an existential frame, at every point of the unit ball below the stop:
exists_chargeCeiling_chamberFlowStep_eq_castSide_of_rate (TunedPairFixedPoint.lean). Outside that
frame a statement about chamberFlowStep is a statement about the truncated map; the zero map
satisfies the size and Lipschitz lines of eq:rgfl-window-estimates.

**The step maps of the flow** `Φ_j : ℝ × K_j → K_{j+1}` (QED3.tex 31a47c5 l.13552–13556):
`chamberFlowStepZero` at `j = 0`, `chamberFlowStepSucc` at `j ≥ 1` (the definitional choice of the
module docstring off the ball). -/
def chamberFlowStep : ∀ j, ℝ → chamberFlowSpace L m T K vK ε α κ j →
    chamberFlowSpace L m T K vK ε α κ (j + 1)
  | 0 => fun μ _ ↦ chamberFlowStepZero ρ L m T K vK ε α κ bE mbar p0 μ
  | j + 1 => fun μ E ↦ chamberFlowStepSucc ρ L m T K vK ε α κ bE mbar p0 j μ E

end Step

section Pair

variable (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]

/-- **The extracted mass of a level** `m(E)` (QED3.tex 31a47c5 eq:rgfl-coupling-recursion
l.13528; [RN1, eq:rg-counterterm-maps]): `0` on the zero space of level `0`, the real part of
`chamberMassExtraction` (site measure `ν' = L^{-3k}/48`, the frozen step typing's) at level
`k ≥ 1`; real on `K_k` (`im_chamberMassExtraction_eq_zero_of_isRealFamily`). -/
def chamberFlowMass : ∀ j, chamberFlowSpace L m T K vK ε α κ j → ℝ
  | 0 => fun _ ↦ 0
  | j + 1 => fun E ↦ (chamberMassExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
      (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) E.1.1).re

/-- **The extracted vacuum of a level** `ε_v(E)` (QED3.tex 31a47c5 eq:rgfl-coupling-recursion
l.13529–13531): `0` at level `0`, the real part of `chamberVacuumExtraction` at level `k ≥ 1`. -/
def chamberFlowVacuum : ∀ j, chamberFlowSpace L m T K vK ε α κ j → ℝ
  | 0 => fun _ ↦ 0
  | j + 1 => fun E ↦ (chamberVacuumExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
      (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) E.1.1).re

variable (ρ : ℝ) {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
  (mbar p0 : ℝ) [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]

/-- **Label RV115-c.** NAMED PAIR, CONDITIONAL IDENTIFICATION. QED3.tex 31a47c5 l.13738–13747 with
l.13669–13708: chamberTunedPair N e is the fixed-point pair of the truncated maps chamberFlowStep on
R_top = h M r_K, K = N + log_L h, v_K = −log(e√h), for N + log_L h ≥ 3, and (0,0) below. It is the
print's P_N(e) for N ≥ N_min when (a) the window estimates hold for chamberFlowStep, (b) Φ_j(m,E) ∈
K_{j+1} on the unit ball for j < k_*, (c) the scale hypotheses hold (13 ≤ L odd,
eq:rgfl-scale-smallness at v_K, 0 < e√h ≤ ē₁, 0 < m̄ ≤ 1). (a) and (b) were OWED when this label
was written (2026-11-16); they are since theorems, with the identification, in an existential frame
(a threshold on the block exponent, a ceiling on e√h, L odd with c_fl L^(−3/8+6/200) ≤ 1/16):
exists_chargeCeiling_chamberFlowStep_window_of_rate,
exists_chargeCeiling_chamberFlowStep_eq_castSide_of_rate and
eventually_exists_chargeCeiling_chamberTunedPair_fixedPoint (TunedPairFixedPoint.lean). READINGS:
level 0 is the zero space; bare unit-mesh mass m̄η; antiperiodic character π/e_j; p₀ a real
binder; the vacuum below N_min is 0 (the print assigns none; no printed clause reads it). Clause
(B) of the leaf holds for m₀ = 0 too: the mass bound of this pair has content for the leaf only
with (a) and (b), that is with that identification.

**The tuned pair of the flow on the side `R = h L^T`** (QED3.tex 31a47c5, the pair
constructed in the proof of `thm:rgfl-terminal-zero-pair`, l.13669–13708): `tunedBarePair` — the
initial mass of the fixed point of eq:rgfl-fixed-point-map and the initial vacuum of
eq:rgfl-backward-vacuum — on the levels `j ≤ t = k_*` (`stopLevel`), at the level family
`chamberFlowSpace`, the weights `w_j^m = e_j^{3/4-8ε}`, `w_j^E = e_j^{1/4-7ε}` (l.13517–13519,
`e_j = exp(-v̂_{K-j})`), the extractions `chamberFlowMass`, `chamberFlowVacuum`, the box energies
`δε_j⁰ = sliceBoxEnergy (Fin 3) L κb (M K'_j) v_j^{p₀}` and the step maps `chamberFlowStep`. -/
def chamberTunedFlowPair (r : ℕ) : ℝ × ℝ :=
  tunedBarePair (stopLevel L m r T K vK) (L : ℝ)
    (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε))
    (fun j ↦ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε))
    (chamberFlowMass L m T K vK ε α κ) (chamberFlowVacuum L m T K vK ε α κ)
    (fun j ↦ sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K j)
      (depthLogCharge L vK (K - j) ^ p0))
    (chamberFlowStep ρ L m T K vK ε α κ bE mbar p0)

end Pair

/-- **Label RV115-c.** NAMED PAIR, CONDITIONAL IDENTIFICATION. QED3.tex 31a47c5 l.13738–13747 with
l.13669–13708: chamberTunedPair N e is the fixed-point pair of the truncated maps chamberFlowStep on
R_top = h M r_K, K = N + log_L h, v_K = −log(e√h), for N + log_L h ≥ 3, and (0,0) below. It is the
print's P_N(e) for N ≥ N_min when (a) the window estimates hold for chamberFlowStep, (b) Φ_j(m,E) ∈
K_{j+1} on the unit ball for j < k_*, (c) the scale hypotheses hold (13 ≤ L odd,
eq:rgfl-scale-smallness at v_K, 0 < e√h ≤ ē₁, 0 < m̄ ≤ 1). (a) and (b) were OWED when this label
was written (2026-11-16); they are since theorems, with the identification, in an existential frame
(a threshold on the block exponent, a ceiling on e√h, L odd with c_fl L^(−3/8+6/200) ≤ 1/16):
exists_chargeCeiling_chamberFlowStep_window_of_rate,
exists_chargeCeiling_chamberFlowStep_eq_castSide_of_rate and
eventually_exists_chargeCeiling_chamberTunedPair_fixedPoint (TunedPairFixedPoint.lean). READINGS:
level 0 is the zero space; bare unit-mesh mass m̄η; antiperiodic character π/e_j; p₀ a real
binder; the vacuum below N_min is 0 (the print assigns none; no printed clause reads it). Clause
(B) of the leaf holds for m₀ = 0 too: the mass bound of this pair has content for the leaf only
with (a) and (b), that is with that identification.

**`P_N(e)`** (QED3.tex 31a47c5 l.13738–13747: "For `N ≥ N_min(R_top, e)` define `P_N(e)` … to
be the pair constructed in the proof of `thm:rgfl-terminal-zero-pair` on the prescribed side
`R_top(e)` … For lower cutoffs set `m_{0,N}(e) = 0`"): with `h = L^{⌊log_L m̄⁻¹⌋}`, the cutoff level
`K = N + log_L h` (eq:rgfl-physical-scales l.13339), `v_K = -log(e √h)` (l.13389), the top side
`R_top = h M r_K = h L^{n + i_0}` (eq:rgfl-reference-sides l.13384, `M = L^n`, `r_K = L^{i_0}`), the
tuned pair of the flow `chamberTunedFlowPair` for `N ≥ N_min = max{0, 3 - log_L h}` (`K ≥ 3`,
eq:rgfl-mesh-threshold l.13459), and `(0, 0)` below (the print assigns the mass `0` there and no
vacuum: the vacuum `0` below the threshold is a recorded choice). The construction parameters —
`ρ`, `L`, `M = L^n`, `r`, `ε`, the Hölder exponent `α`, the decay rate `κ`, the block basis, `m̄`,
`p₀` and the generator orders — are binders, as the print suppresses them (l.13745–13746). -/
def chamberTunedPair (ρ : ℝ) (L : ℕ) [NeZero L] (n r : ℕ) (ε α κ : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (mbar p0 : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] (N : ℕ) (e : ℝ) : ℝ × ℝ :=
  if 3 ≤ N + (Int.log L mbar⁻¹).toNat then
    chamberTunedFlowPair L n
      (n + depthSizeExp L r (-Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ))) 0)
      (N + (Int.log L mbar⁻¹).toNat) (-Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)))
      ε α κ ρ bE mbar p0 r
  else (0, 0)

/-! ### The specification: a reduction on the window estimates -/

section Spec

variable (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  (ρ : ℝ) {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
  (mbar p0 : ℝ) [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] (r : ℕ)

/-- **Label RV115-d.** REDUCTION on eq:rgfl-window-estimates FOR THE TRUNCATED MAPS chamberFlowStep
and on the three scalar bounds (QED3.tex 31a47c5 thm:rgfl-terminal-zero-pair l.13647–13667; NOT the
source statement). The premises hΦ, hΦ′ are satisfied by the zero map and do not contain Φ_j(m,E) ∈
K_{j+1}; the recursion in the conclusion is the print's only together with that membership on the
ball. Owed besides, when this label was written (2026-11-16): the identification with the
restriction of the full trajectory (l.13700–13705) and the ‖·‖^x clause. Since then: hΦ, hΦ′ are
exists_chargeCeiling_chamberFlowStep_window_of_rate and the membership is
exists_chargeCeiling_chamberFlowStep_eq_castSide_of_rate (TunedPairFixedPoint.lean); the
restriction and the ‖·‖^x clause are clauses (4) and (5) of
exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate (ChamberFlowPairControlled.lean).

**eq:rgfl-tuned-bounds and eq:rgfl-backward-vacuum for the named pair: a REDUCTION on
eq:rgfl-window-estimates** (QED3.tex 31a47c5 `thm:rgfl-terminal-zero-pair` l.13647–13667, proof
l.13669–13733; NOT the source statement). PREMISES, FIRST: `hΦ`, `hΦ'` are the size and Lipschitz
lines of eq:rgfl-window-estimates (l.13566–13571) for the step maps `chamberFlowStep` on the
levels `j < t` — the "Moreover" sentence of `thm:rgnl-current-step` (l.12717–12722) and
eq:rgnl-coupling-Lipschitz (l.12534) in one-connection form, and at `j = 0` the level-zero
sentence with an `m`-Lipschitz bound (owed by lanes C9 and C9-B when this label was written,
2026-11-16; since then `exists_chargeCeiling_chamberFlowStep_window_of_rate`, TunedPairFixedPoint,
in its existential frame); `hmE` (the
extraction line of eq:rgfl-window-estimates; carrier supplier on `K_k^ℂ`:
`norm_chamberMassExtraction_sub_le_window`), `hεv` (eq:rg-counterterm-bounds, l.8851–8855;
supplier `norm_chamberVacuumExtraction_le_of_mem_chamberSingleActivitySpace`) and `hδε`
(`|δε_j⁰| ≤ e_j^7`; supplier `sliceBoxEnergy_rpow_neg_log_nonneg_and_le_pow_seven_of_le`) are
premises: their discharge at the level family, owed when this label was written, is in
`chamberTunedFlowPair_spec_of_printed` (TunedPairPrinted: the extraction line, the vacuum and
box-energy bounds at the flow data); `hcharge` is eq:rgfl-scale-smallness at the
stop (l.13369–13370), a standing assumption of the print. Discharged here: `e_j > 0`,
`e_{j+1} = √L e_j` below the stop (`t ≤ K`), `m(0) = 0`. Conclusion: the pair is `(m_0, ε^v_0)` of
the defined trajectory, `m_t = 0`, `E_0 = 0`, `ε^v_t = 0`, the backward mass, forward activity and
vacuum recursions, `|m_j| ≤ ⅛ e_j^{3/4-8ε}`, `‖E_j‖ ≤ 4 e_j^{1/4-6ε}`, `|ε^v_j| ≤ 5 c e_j^{1/4-6ε}`.
Owed for the print's statement when this label was written (2026-11-16): the identification with
the restriction of the full trajectory (l.13700–13705, `prop:rgfl-continuation`) and the `‖·‖^x`
clause; since then clauses (4) and (5) of
`exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate` (ChamberFlowPairControlled). -/
theorem chamberTunedFlowPair_spec {c : ℝ} {e : ℕ → ℝ}
    (he_def : e = fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) (hL : 13 ≤ L)
    (hL58 : (L : ℝ) ^ (-5 / 8 : ℝ) ≤ 1 / 4) (hc : 1 ≤ c) (hε : 0 < ε) (hε200 : ε ≤ 1 / 200)
    (htK : stopLevel L m r T K vK ≤ K)
    (hcharge : (c + 2) * e (stopLevel L m r T K vK) ^ ε ≤ (1 - (L : ℝ) ^ (-ε / 2)) / 16)
    (hmE : ∀ j < stopLevel L m r T K vK, ∀ E E' : chamberFlowSpace L m T K vK ε α κ j,
      ‖E‖ ≤ e j ^ (1 / 4 - 7 * ε) → ‖E'‖ ≤ e j ^ (1 / 4 - 7 * ε) →
      |chamberFlowMass L m T K vK ε α κ j E - chamberFlowMass L m T K vK ε α κ j E'| ≤
        c * e j ^ ε * e j ^ (3 / 4 - 8 * ε) * (‖E - E'‖ / e j ^ (1 / 4 - 7 * ε)))
    (hΦ : ∀ j < stopLevel L m r T K vK, ∀ (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κ j),
      |μ| ≤ e j ^ (3 / 4 - 8 * ε) → ‖E‖ ≤ e j ^ (1 / 4 - 7 * ε) →
      ‖chamberFlowStep ρ L m T K vK ε α κ bE mbar p0 j μ E‖ ≤
        e (j + 1) ^ (1 / 4 - 7 * ε) * (‖E‖ / e j ^ (1 / 4 - 7 * ε) / 16 + 2 * e (j + 1) ^ ε))
    (hΦ' : ∀ j < stopLevel L m r T K vK, ∀ (μ μ' : ℝ) (E E' : chamberFlowSpace L m T K vK ε α κ j),
      |μ| ≤ e j ^ (3 / 4 - 8 * ε) → |μ'| ≤ e j ^ (3 / 4 - 8 * ε) →
      ‖E‖ ≤ e j ^ (1 / 4 - 7 * ε) → ‖E'‖ ≤ e j ^ (1 / 4 - 7 * ε) →
      ‖chamberFlowStep ρ L m T K vK ε α κ bE mbar p0 j μ E -
          chamberFlowStep ρ L m T K vK ε α κ bE mbar p0 j μ' E'‖ ≤
        e (j + 1) ^ (1 / 4 - 7 * ε) * (‖E - E'‖ / e j ^ (1 / 4 - 7 * ε) / 16 + e (j + 1) ^ ε *
          (|μ - μ'| / e j ^ (3 / 4 - 8 * ε) + ‖E - E'‖ / e j ^ (1 / 4 - 7 * ε))))
    (hεv : ∀ j < stopLevel L m r T K vK, ∀ E : chamberFlowSpace L m T K vK ε α κ j,
      ‖E‖ ≤ e j ^ (1 / 4 - 7 * ε) → |chamberFlowVacuum L m T K vK ε α κ j E| ≤ c * ‖E‖)
    (hδε : ∀ j < stopLevel L m r T K vK, |sliceBoxEnergy (Fin 3) L κb
      (L ^ m * chamberFlowSide L m T K j) (depthLogCharge L vK (K - j) ^ p0)| ≤ e j ^ (7 : ℝ)) :
    let t := stopLevel L m r T K vK
    let mj := tunedFlowMass t L (fun j ↦ e j ^ (3 / 4 - 8 * ε)) (fun j ↦ e j ^ (1 / 4 - 7 * ε))
      (chamberFlowMass L m T K vK ε α κ) (chamberFlowStep ρ L m T K vK ε α κ bE mbar p0)
    let Ej := tunedFlowActivity t L (fun j ↦ e j ^ (3 / 4 - 8 * ε))
      (fun j ↦ e j ^ (1 / 4 - 7 * ε)) (chamberFlowMass L m T K vK ε α κ)
      (chamberFlowStep ρ L m T K vK ε α κ bE mbar p0)
    let v := tunedFlowVacuum t L (fun i ↦ chamberFlowVacuum L m T K vK ε α κ i (Ej i) +
      sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K i)
        (depthLogCharge L vK (K - i) ^ p0))
    chamberTunedFlowPair L m T K vK ε α κ ρ bE mbar p0 r = (mj 0, v 0) ∧
      mj t = 0 ∧ Ej 0 = 0 ∧ v t = 0 ∧
      (∀ j < t, mj j = (L : ℝ)⁻¹ * mj (j + 1) - chamberFlowMass L m T K vK ε α κ j (Ej j) ∧
        Ej (j + 1) = chamberFlowStep ρ L m T K vK ε α κ bE mbar p0 j (mj j) (Ej j) ∧
        v (j + 1) = (L : ℝ) ^ 3 * (v j + (chamberFlowVacuum L m T K vK ε α κ j (Ej j) +
          sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K j)
            (depthLogCharge L vK (K - j) ^ p0)))) ∧
      ∀ j ≤ t, |mj j| ≤ 1 / 8 * e j ^ (3 / 4 - 8 * ε) ∧ ‖Ej j‖ ≤ 4 * e j ^ (1 / 4 - 6 * ε) ∧
        |v j| ≤ 5 * c * e j ^ (1 / 4 - 6 * ε) := by
  subst he_def
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hrun : ∀ j < stopLevel L m r T K vK, Real.exp (-depthLogCharge L vK (K - (j + 1))) =
      Real.sqrt L * Real.exp (-depthLogCharge L vK (K - j)) := fun j hj ↦ by
    have hs : K - j = K - (j + 1) + 1 := by omega
    rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1)), mul_comm]
  have hmE0 : ∀ j < stopLevel L m r T K vK, chamberFlowMass L m T K vK ε α κ j 0 = 0 := by
    intro j _
    cases j with
    | zero => rfl
    | succ j => exact (congrArg Complex.re (chamberMassExtraction_zero _ _)).trans Complex.zero_re
  exact tunedBarePair_spec (chamberFlowMass L m T K vK ε α κ) (chamberFlowVacuum L m T K vK ε α κ)
    _ (chamberFlowStep ρ L m T K vK ε α κ bE mbar p0) (by exact_mod_cast hL) hL58 hc hε hε200
    (fun j _ ↦ Real.exp_pos _) hrun hcharge hmE0 hmE hΦ hΦ' hεv hδε

end Spec

/-- **The level-zero charge is the bare charge** (eq:rgfl-physical-scales l.13338–13341 at `j = 0`:
`e_0 = e √a_0 = e √η = q`): for `e > 0`, `v_K = -log(e √h)` with `h = L^H` and `K = N + H`,
`exp(-v̂_K) = e √(L^{-N})`. -/
theorem exp_neg_depthLogCharge_eq_bareCharge {L : ℕ} [NeZero L] (N H : ℕ) {e : ℝ} (he : 0 < e) :
    Real.exp (-depthLogCharge L (-Real.log (e * √((L ^ H : ℕ) : ℝ))) (N + H)) =
      e * √((L : ℝ) ^ (-(N : ℤ))) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hs0 : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hsq : ∀ n : ℕ, Real.sqrt ((L : ℝ) ^ n) = Real.sqrt L ^ n := fun n ↦ by
    rw [show ((L : ℝ) ^ n) = (Real.sqrt L ^ n) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hL0.le],
      Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)]
  have hx : 0 < e * √((L ^ H : ℕ) : ℝ) :=
    mul_pos he (Real.sqrt_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) H)))
  have key := exp_neg_depthLogCharge_mul_sqrt_pow
    (vK := -Real.log (e * √((L ^ H : ℕ) : ℝ))) (NeZero.pos L) (N + H)
  set x := Real.exp (-depthLogCharge L (-Real.log (e * √((L ^ H : ℕ) : ℝ))) (N + H)) with hxdef
  rw [neg_neg, Real.exp_log hx, Nat.cast_pow, hsq, pow_add, ← mul_assoc] at key
  have hH : 0 < Real.sqrt L ^ H := pow_pos hs0 H
  have hN : 0 < Real.sqrt L ^ N := pow_pos hs0 N
  have h1 : x * Real.sqrt L ^ N = e := mul_right_cancel₀ hH.ne' key
  rw [zpow_neg, zpow_natCast, Real.sqrt_inv, hsq, ← h1, mul_assoc, mul_inv_cancel₀ hN.ne',
    mul_one]

section Leaf

variable (ρ : ℝ) (L : ℕ) [NeZero L] (n r : ℕ) (ε α κ : ℝ) {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (mbar p0 : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]

/-- **Below the threshold the pair is `(0, 0)`** (QED3.tex 31a47c5 l.13747, "For lower cutoffs set
`m_{0,N}(e) = 0`"; the vacuum `0` is the recorded choice): for `N + log_L h < 3`. -/
theorem chamberTunedPair_of_lt (N : ℕ) (e : ℝ) (hN : N + (Int.log L mbar⁻¹).toNat < 3) :
    chamberTunedPair ρ L n r ε α κ bE mbar p0 N e = (0, 0) := by
  unfold chamberTunedPair
  split_ifs with h
  · omega
  · rfl

/-- **Label RV115-c.** NAMED PAIR, CONDITIONAL IDENTIFICATION. QED3.tex 31a47c5 l.13738–13747 with
l.13669–13708: chamberTunedPair N e is the fixed-point pair of the truncated maps chamberFlowStep on
R_top = h M r_K, K = N + log_L h, v_K = −log(e√h), for N + log_L h ≥ 3, and (0,0) below. It is the
print's P_N(e) for N ≥ N_min when (a) the window estimates hold for chamberFlowStep, (b) Φ_j(m,E) ∈
K_{j+1} on the unit ball for j < k_*, (c) the scale hypotheses hold (13 ≤ L odd,
eq:rgfl-scale-smallness at v_K, 0 < e√h ≤ ē₁, 0 < m̄ ≤ 1). (a) and (b) were OWED when this label
was written (2026-11-16); they are since theorems, with the identification, in an existential frame
(a threshold on the block exponent, a ceiling on e√h, L odd with c_fl L^(−3/8+6/200) ≤ 1/16):
exists_chargeCeiling_chamberFlowStep_window_of_rate,
exists_chargeCeiling_chamberFlowStep_eq_castSide_of_rate and
eventually_exists_chargeCeiling_chamberTunedPair_fixedPoint (TunedPairFixedPoint.lean). READINGS:
level 0 is the zero space; bare unit-mesh mass m̄η; antiperiodic character π/e_j; p₀ a real
binder; the vacuum below N_min is 0 (the print assigns none; no printed clause reads it). Clause
(B) of the leaf holds for m₀ = 0 too: the mass bound of this pair has content for the leaf only
with (a) and (b), that is with that identification.

**The mass clause of the named pair in the shape of clause (B) of
`AbelianGauge.exists_commonPair_referenceWick_le`** (eq:rgfl-bare-mass-bound l.13765–13768, by
l.13800–13803 on the top torus): `|m_{0,N}(e)| ≤ ⅛ (e √(L^{-N}))^{3/4-8ε}` for every cutoff `N`
and charge `e > 0`. A REDUCTION: above the threshold `N_min` it takes `hflow`, the level-zero mass
line `|m_0| ≤ ⅛ e_0^{3/4-8ε}` of the flow pair on the top side (the `j = 0` line of
`chamberTunedFlowPair_spec`, itself a reduction on eq:rgfl-window-estimates); the level-zero charge
is the bare charge `e_0 = e √η` (`exp_neg_depthLogCharge_eq_bareCharge`); below the threshold the
mass is `0` (`chamberTunedPair_of_lt`). -/
theorem abs_chamberTunedPair_fst_le (N : ℕ) {e : ℝ} (he : 0 < e)
    (hflow : 3 ≤ N + (Int.log L mbar⁻¹).toNat →
      |(chamberTunedFlowPair L n
        (n + depthSizeExp L r (-Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ))) 0)
        (N + (Int.log L mbar⁻¹).toNat) (-Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)))
        ε α κ ρ bE mbar p0 r).1| ≤
        1 / 8 * Real.exp (-depthLogCharge L (-Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)))
          (N + (Int.log L mbar⁻¹).toNat)) ^ (3 / 4 - 8 * ε)) :
    |(chamberTunedPair ρ L n r ε α κ bE mbar p0 N e).1| ≤
      1 / 8 * (e * √((L : ℝ) ^ (-(N : ℤ)))) ^ (3 / 4 - 8 * ε) := by
  unfold chamberTunedPair
  split_ifs with hN
  · rw [← exp_neg_depthLogCharge_eq_bareCharge N (Int.log L mbar⁻¹).toNat he]
    exact hflow hN
  · dsimp only
    rw [abs_zero]
    positivity

end Leaf

end AbelianGauge
