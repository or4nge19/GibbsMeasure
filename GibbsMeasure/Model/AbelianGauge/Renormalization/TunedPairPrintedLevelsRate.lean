/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairPrintedLevels
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSingleStepFlowStopRate

/-!
# The tuned pair on the printed maps with the levels `k ≥ 1` discharged, at every decay rate

`exists_chargeCeiling_chamberTunedFlowPair_spec_of_printed_zero` (TunedPairPrintedLevels)
discharges the premise `hprint` of `chamberTunedFlowPair_spec_of_printed` (TunedPairPrinted) at
the levels `k = j + 1 < k_*` at ONE existential decay rate. This file states it for EVERY rate `κ`
of eq:rg-contraction-polymer-parameters that the print leaves free in its window (QED3.tex
31a47c5 l.10016–10019, `7 κ₀ + 7 ≤ κ ≤ L (κ - 6 κ₀ - 4) - 1`):

* `exists_chargeCeiling_chamberTunedFlowPair_spec_of_printed_zero_of_rate`: the specification of
  the tuned pair at every rate `κ_d` of the window, a REDUCTION on the level-zero premise
  `hprint₀` AT THAT RATE (so at every rate of the window) and on two smallness hypotheses at the
  stop, the printed charge hypothesis `hcharge` and `e_{k_*} ≤ ē` below one existential ceiling.
  Proof: the proof of the one-rate statement from
  `exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel_of_rate`
  (ChamberSingleStepFlowStopRate).

No carrier statement is edited.

## References

* QED3.tex (31a47c5): thm:rgfl-terminal-zero-pair (l.13647–13667) and its proof (l.13669–13733),
  eq:rgfl-window-estimates (l.13552–13590), prop:rgfl-scales (l.13403–13431);
  eq:rg-contraction-polymer-parameters (l.10016–10019).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

section EveryRate

/-- **REDUCTION on the level-zero premise `hprint₀` at the rate `κ_d` of the conclusion (lane
C9-B, named first), for every rate `κ_d` of the window, and on two smallness hypotheses at the
stop, `hcharge` and `e_{k_*} ≤ ē`.** The conclusion at a rate needs `hprint₀` at that rate: the
specification at every rate of the window needs the level-zero statement at every rate of the
window (l.13587–13588 at every `κ` of l.10016–10019).

WEAKER THAN THE PRINT, said first: the existential frame (for each rate `κ_d` and each `ε` an
existential `C^F` inside the fixed charge condition, hidden in the proof; an existential threshold
on the exponent `m` of the cube side `L^m`; an existential charge ceiling `ē`, asked of the charge
at the stop: that the print's `e √h ≤ ē₁ ≤ ē₀`, l.13380, l.13415, implies `e_{k_*} ≤ ē` is not
shown; the fixed charge condition and the box radius are entries of the print's ceiling
inventory, l.21094, l.21119); the levels `k ≥ 1` use lane C9-B's determinant theorem inside the
proof (no determinant premise), on the cornered convention; READING / OPEN for the contraction part
(the print does not write
the contraction on the one-connection space `K_k` on which eq:rgfl-window-estimates is stated,
l.13552–13573; it cites the pair statement prop:rg-activity-contraction, l.10013–10039, cited at
l.13579–13581, whose proof, l.10041–10203, is on the pair spaces, and the restriction sentences,
l.8673–8678, l.10037–10038, l.13544–13546; the contraction on `K_k` is that proof read at one
connection); QED3.tex 31a47c5 thm:rgfl-terminal-zero-pair (l.13647–13667) is a theorem, and the
identification with the restriction of the full trajectory (l.13700–13705) and the `‖·‖^x` clause
(l.13574) are not stated (as in `chamberTunedFlowPair_spec_of_printed`). The rate is NOT a
weakening here: every rate of the window.

ORDER OF THE BINDERS: the rate `κ_d` first (every rate of the window), then `ε`, then (hidden)
`C^F`, then the threshold on `m`, then `p₀`, then the ceiling `ē` (after the rate, `ε`, `m` and
`p₀`; the print chooses the charge after the constants and `p₀`, l.13356–13357), then the data
`r, T, K, v_K, m̄, c, e`, then the premises.

PREMISES, FIRST. `hprint₀`: at level zero and at the rate `κ_d`, for `|μ| ≤ w_0^m`, the
restricted level-zero one-connection family (a) is the family of a member of `K_1`, (b) has the
size line and (c) the Lipschitz line of eq:rgfl-window-estimates with `E = 0` (l.13587–13588);
`hcharge`: eq:rgfl-scale-smallness at the stop (l.13369–13370); `e_{k_*} ≤ ē`. DISCHARGED: `hprint`
at every level `k = j + 1 < k_*` at the rate `κ_d`
(`exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel_of_rate`), `13 ≤ L` and
`L^{-5/8} ≤ 1/4` (from `L ≥ 4^8`; the print's `L^{-5/8} ≤ 1/4`, l.13378, follows from `L ≥ 13`,
l.13358), `κ₀ ≤ κ_d`. KEPT: the hypotheses of prop:rgfl-scales (`r ≥ 2`, the scale condition,
`v_K^r > 31 L + 16`, `𝔫_0 ≤ 0`, `K > s_*`), `v_K ≥ 15`, `c ≥ 61 c_X K_pol`, `p₀ ≥ 1`, `m̄ > 0`
(l.13335), and the numerical hypotheses of the window estimates (odd `L ≥ 4^8`,
`2400 ≤ L^{1/8-3/400}`, the parameter choice `c_fl L^{-3/8+6/200} ≤ 1/16`, l.13377). CONCLUSION:
that of `chamberTunedFlowPair_spec_of_printed` at `κ := κ_d` (the pair is `(m_0, ε^v_0)` of the
trajectory, `m_t = 0`, `E_0 = 0`, `ε^v_t = 0`, the three recursions, eq:rgfl-tuned-bounds), for
EVERY rate `κ_d` of the window, every `0 < ε ≤ 1/200` with `1 - ε < α`, every large `m` and every
`p₀`. THE TEXT IS A COPY (python): the statement is TunedPairPrintedLevels L86–333 verbatim
except two lines: L86, the name with the suffix `_of_rate`, and L97,
`∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧`, which reads here
`∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →`; the proof is L334–358 with
the elimination of the one-rate statement below the stop and of its rate (L347–350) replaced by
the introduction of the rate and `ε` and the every-rate statement below the stop at them.

HYPOTHESES ON `L`: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)` follow from the third,
`61 c_X K_pol L^{-3/8+6/200} ≤ 1/16` (the print's l.13377 at `c_fl = 61 c_X K_pol`, l.20876, with
`c_X = 54`, `K_pol = 72^{54}/36`): it gives `L^{69/200} ≥ 1464 · 72^{54}`, hence
`L^{47/400} > 72^{18}`. This implication is arithmetic and is not proved in this file. `1 - ε < α`
at the levels `≥ 1`, beside `1 - ε̄ < α < 1` with `ε̄ = 1/200` (l.20874, l.20879) and
`0 < ε ≤ 1/200` (l.13374): not decided against the print. -/
theorem exists_chargeCeiling_chamberTunedFlowPair_spec_of_printed_zero_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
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
      ∀ (r T K : ℕ) (vK mbar c : ℝ) (e : ℕ → ℝ),
      (∀ h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧
        m + 2 ≤ T + (K - (0 + 1)),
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
        (Nat.cast_pos.2 (NeZero.pos L)) _) he);
      ((∀ μ : ℝ,
          |μ| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
          ∃ F : chamberRealSingleActivitySpace (L * L ^ 0)
            (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (chamberFlowSide L m T K 0)
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α κd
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
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) Y A)) ∧
      (∀ μ : ℝ,
          |μ| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
          ∀ F : chamberRealSingleActivitySpace (L * L ^ 0)
            (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (chamberFlowSide L m T K 0)
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α κd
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
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) Y A) →
          ‖F‖ ≤
            ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK K)) ^ (1 / 4 - 7 * ε) *
              (2 * ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ ε)) ∧
      ∀ μ μ' : ℝ,
          |μ| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
          |μ'| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
          ∀ F : chamberRealSingleActivitySpace (L * L ^ 0)
            (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (chamberFlowSide L m T K 0)
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α κd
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
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) Y A) →
          ∀ F' : chamberRealSingleActivitySpace (L * L ^ 0)
            (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (chamberFlowSide L m T K 0)
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F'.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0)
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
                  (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ' : ℂ)
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
                  (depthLogCharge L vK K ^ p0)
                  (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                    activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                      (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                  (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (connectedPolymers (L * chamberFlowSide L m T K 0))
                  (connectedPolymers (L * chamberFlowSide L m T K 0)) Y A) →
          ‖F - F'‖ ≤
            ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK K)) ^ (1 / 4 - 7 * ε) *
              (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ ε *
                (|μ - μ'| / Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε))))) →
      e = (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) →
      (c + 2) * e (stopLevel L m r T K vK) ^ ε ≤ (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      e (stopLevel L m r T K vK) ≤ ē →
    let t := stopLevel L m r T K vK
    let mj := tunedFlowMass t L (fun j ↦ e j ^ (3 / 4 - 8 * ε)) (fun j ↦ e j ^ (1 / 4 - 7 * ε))
      (chamberFlowMass L m T K vK ε α κd) (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)
    let Ej := tunedFlowActivity t L (fun j ↦ e j ^ (3 / 4 - 8 * ε))
      (fun j ↦ e j ^ (1 / 4 - 7 * ε)) (chamberFlowMass L m T K vK ε α κd)
      (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)
    let v := tunedFlowVacuum t L (fun i ↦ chamberFlowVacuum L m T K vK ε α κd i (Ej i) +
      sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K i)
        (depthLogCharge L vK (K - i) ^ p0))
    chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r = (mj 0, v 0) ∧
      mj t = 0 ∧ Ej 0 = 0 ∧ v t = 0 ∧
      (∀ j < t, mj j = (L : ℝ)⁻¹ * mj (j + 1) - chamberFlowMass L m T K vK ε α κd j (Ej j) ∧
        Ej (j + 1) = chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j (mj j) (Ej j) ∧
        v (j + 1) = (L : ℝ) ^ 3 * (v j + (chamberFlowVacuum L m T K vK ε α κd j (Ej j) +
          sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K j)
            (depthLogCharge L vK (K - j) ^ p0)))) ∧
      ∀ j ≤ t, |mj j| ≤ 1 / 8 * e j ^ (3 / 4 - 8 * ε) ∧ ‖Ej j‖ ≤ 4 * e j ^ (1 / 4 - 6 * ε) ∧
        |v j| ≤ 5 * c * e j ^ (1 / 4 - 6 * ε)
    := by
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL58 : (L : ℝ) ^ (-5 / 8 : ℝ) ≤ 1 / 4 := by
    have hL16 : (16 : ℝ) ≤ L := by exact_mod_cast (le_trans (by norm_num) hL8 : 16 ≤ L)
    have hx0 : (0 : ℝ) < L := by linarith
    have hs : (4 : ℝ) ≤ Real.sqrt L := by
      rw [show (4 : ℝ) = Real.sqrt 16 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hL16
    rw [Real.sqrt_eq_rpow] at hs
    have h4 : (4 : ℝ) ≤ (L : ℝ) ^ (5 / 8 : ℝ) :=
      hs.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    rw [show (-5 / 8 : ℝ) = -(5 / 8) by norm_num, Real.rpow_neg hx0.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  intro κd hκd1 hκd2 ε hε hεbar hα
  have hκd : decay₀ ≤ κd := by linarith [decay₀_nonneg, hκd1]
  refine (exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel_of_rate hρ hρ1 L hL hL8
    hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).mono fun m hm p0 ↦ ?_
  refine (hm p0).elim fun ē hē ↦ ⟨ē, hē.1,
    fun r T K vK mbar c e hprint₀ he_def hcharge hvK hr hscale h31 hT hK hc hp0 hmbar hstop ↦ ?_⟩
  have hstop' : Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē := by
    subst he_def
    exact hstop
  exact chamberTunedFlowPair_spec_of_printed ρ L m T K vK ε α κd bE mbar p0 r
    (hē.2 r T K vK mbar (by linarith) hr hscale h31 hT hK hmbar hstop') hprint₀ he_def hcharge
    hL13 hL hvK hscale h31 hT hK hL58 hc hε hεbar hκd hp0

end EveryRate

end AbelianGauge
