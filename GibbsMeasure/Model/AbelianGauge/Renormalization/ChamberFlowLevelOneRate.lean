/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowLevelOne
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSingleStepFlowStopRate

/-!
# The premise of the tuned pair at the first level below the stop, at every decay rate

`exists_odd_baseScale_chamberFlowLevel_printed_one` (ChamberFlowLevelOne) applies the flow-level
statement below the stop to the data of `exists_odd_baseScale_chamberFlowStop_hypotheses`
(ChamberFlowStopWitness) at the ONE existential rate of that statement. The data of the witness
do not depend on the rate. This file applies the every-rate flow-level statement to the same
data, so that Lean checks the match at EVERY rate `κ` of eq:rg-contraction-polymer-parameters that
the print leaves free in its window (QED3.tex 31a47c5 l.10016–10019,
`7 κ₀ + 7 ≤ κ ≤ L (κ - 6 κ₀ - 4) - 1`):

* `exists_odd_baseScale_chamberFlowLevel_printed_one_of_rate`: at the odd `L` of the witness and
  its reflection eigenbasis, for every rate `κ_d` of the window, every `0 < ε ≤ 1/200` with
  `1 - ε < α`, every large `m` and every `p₀` there are data `r, T, K, v_K, m̄` (the print's top
  torus `T = m + i₀`, the hypotheses of prop:rgfl-scales, the level `0 + 1` below the stop with
  its level data) at which the premise `hprint` of the tuned pair holds at the level `k = 1` and
  the rate `κ_d` (eq:rgfl-window-estimates l.13552–13573).

The tuned pair is NOT applied here: it keeps the level-zero premise `hprint₀` (l.13587–13588), so
for it the match of the witness stays textual. No carrier statement is edited.

## References

* QED3.tex (31a47c5): §RGFL eq:rgfl-window-estimates (l.13552–13573), prop:rgfl-scales
  (l.13403–13431), the two tori (l.13384–13392), the levels of the flow (l.13672–13673);
  eq:rg-contraction-polymer-parameters (l.10016–10019).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

section EveryRate

/-- WEAKER than the print, said first: the existential frame (inside the flow-level statement, for
each rate `κ_d` and each `ε`, an existential `C^F` in the fixed charge condition and an
existential threshold on `m`; its existential charge ceiling, below which the charge at the stop
lies at the data; that the print's conditions imply them is not shown); the `‖·‖^x` size clause
(l.13574) is not stated; only the level `k = 0 + 1`, the first below the stop, is concluded; the
data are existential (`r = 2`, `K = s_* + m + 4`, `m̄ = 1` and a large `v_K` in the proof of the
witness); as the flow-level statement, its size line uses lane C9-B's determinant theorem inside the
proof (no determinant premise), on the cornered convention, and READING / OPEN for the contraction
part (the contraction
on `K_k` is the pair proof of prop:rg-activity-contraction, l.10041–10203, read at one
connection). The rate is NOT a weakening here: every rate of the window.

ORDER OF THE BINDERS: `L` and `bE` (existential, those of the witness, before the rate); then the
rate `κ_d` (every rate of the window), then `ε`, then the threshold on `m`, then `p₀`, then the
data `r, T, K, v_K, m̄` (existential; the ceiling of the flow-level statement is hidden: it is
chosen after the rate, `ε`, `m` and `p₀`, and the data below it).

**The premise `hprint` of the tuned pair at the first level below the stop, at the witness data,
at EVERY decay rate** (QED3.tex 31a47c5 eq:rgfl-window-estimates l.13552–13573 at the level
`k = 1 < k_*` of l.13672–13673; prop:rgfl-scales l.13403–13431; the top torus of the two tori,
l.13384–13392). There is an odd `L` with `L ≥ 4^8`, `2400 ≤ L^{1/8-3/400}`, the parameter choice
`c_fl L^{-3/8+6/200} ≤ 1/16` (l.10187–10188, l.13377) and a reflection eigenbasis `bE` of
`ker τ_0` such that for EVERY rate `κ_d` of the window `7 κ₀ + 7 ≤ κ_d ≤ L (κ_d - 6 κ₀ - 4) - 1`,
every `0 < ε ≤ 1/200` with `1 - ε < α`, every large `m` and every `p₀` there are `r, T, K, v_K, m̄`
with `T = m + i₀`, `v_K ≥ 1`, the hypotheses of prop:rgfl-scales, `m̄ > 0` (l.13335), the level
`0 + 1 < k_*` and its level data `h`, at which the printed output `chamberSingleStepActivity`
satisfies the premise of `norm_chamberFlowStepSucc_le_of_printed` at `k = 0 + 1` and the rate
`κ_d`. Proof: the data of `exists_odd_baseScale_chamberFlowStop_hypotheses` are passed to the
every-rate flow-level statement
`exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel_of_rate` conjunct by conjunct, as
the hypotheses it asks for, so Lean checks each match at every rate. THE TEXT IS A COPY (python):
the statement is ChamberFlowLevelOne L87–236 verbatim except two lines: L87, the name with the
suffix `_of_rate`, and L96,
`∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧`, which reads here
`∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →`; the proof is L237–263
with the instance introduced at L244 and the elimination of the one-rate flow-level statement and
of its rate (L245–247) replaced by one introduction of the instance, the rate and `ε` and the
every-rate flow-level statement at them.

HYPOTHESES ON `L`, named: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)`, beside the print's odd
`L ≥ 13` (l.13358) with `c_fl L^{-3/8+6/200} ≤ 1/16` and `L^{-5/8} ≤ 1/4` (l.13377–13378): they
follow from the print's condition `c_fl L^{−3/8+6/200} ≤ 1/16` (l.13377)
(`four_pow_le_and_le_rpow_of_flowParameter`). `1 - ε < α` at the levels `≥ 1`,
beside `1 - ε̄ < α < 1` with `ε̄ = 1/200` (l.20874, l.20879) and `0 < ε ≤ 1/200` (l.13374): not
decided against the print. -/
theorem exists_odd_baseScale_chamberFlowLevel_printed_one_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] :
    ∃ L : ℕ, Odd L ∧ 4 ^ 8 ≤ L ∧ 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400) ∧
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 ∧
      ∃ bE : OrthonormalBasis (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) L))) ℝ
        (blockAxialKernel (Fin 3) L), IsReflectionEigenbasis bE ∧ ∀ [NeZero L],
      ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ (r T K : ℕ) (vK mbar : ℝ), T = m + depthSizeExp L r vK 0 ∧
      1 ≤ vK ∧ 2 ≤ r ∧ (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) ∧
      (31 * L + 16 : ℝ) < vK ^ r ∧ depthSizeIndex L m r T vK 0 ≤ 0 ∧ stopDepth L m r T vK < K ∧
      0 < mbar ∧ 0 + 1 < stopLevel L m r T K vK ∧
      ∃ h : 1 < L ∧ 0 < depthLogCharge L vK (K - (0 + 1)) ∧ 0 + 1 + 1 ≤ K ∧
        m + 2 ≤ T + (K - (0 + 1 + 1)),
    haveI hp : Fact (0 < depthLogCharge L vK (K - (0 + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK (K - (0 + 1))) := Real.exp_pos _
    haveI hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
        (by exact_mod_cast h.1)))) (Real.rpow_pos_of_pos he _)) four_pos
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g, 0 < legWeight (N := L ^ (0 + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (0 + 1)))) (sc := L ^ (0 + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (0 + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (-1 / 4 + ε) / 4) g) :=
      ⟨legWeight_pos hw hw₁ hw₂⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
        (N := L ^ (0 + 1) * (L * (L ^ m * chamberFlowSide L m T K (0 + 1))))
        (sc := L ^ (0 + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (0 + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (-1 / 4 + ε) / 4))
        (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (0 + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact one_pos
        · exact legWeight_pos hw hw₁ hw₂ b⟩
    haveI hd : DecidablePred fun S : Finset (ActivityLeg (L ^ (0 + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (0 + 1)))) (L ^ (0 + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦
        S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ (0 + 1) * (L ^ m * chamberFlowSide L m T K (0 + 1)))
        (L * L ^ (0 + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he);
      ((∀ (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κd (0 + 1)),
          |μ| ≤ Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (3 / 4 - 8 * ε) →
          ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (1 / 4 - 7 * ε) →
          ∃ F : chamberRealSingleActivitySpace (L * L ^ (0 + 1))
            (L ^ m * chamberFlowSide L m T K (0 + 1)) (L ^ m) (chamberFlowSide L m T K (0 + 1))
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ (0 + 1))
              (L ^ m * chamberFlowSide L m T K (0 + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε 3))
              (chamberSingleStepActivity ρ L α bE (L ^ m) (0 + 1) (chamberFlowSide L m T K (0 + 1))
                (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (0 + 1))))
                (depthLogCharge L vK (K - (0 + 1)) ^ p0) μ E.1.1)) ∧
      (∀ (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κd (0 + 1)),
          |μ| ≤ Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (3 / 4 - 8 * ε) →
          ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (1 / 4 - 7 * ε) →
          ∀ F : chamberRealSingleActivitySpace (L * L ^ (0 + 1))
            (L ^ m * chamberFlowSide L m T K (0 + 1)) (L ^ m) (chamberFlowSide L m T K (0 + 1))
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ (0 + 1))
              (L ^ m * chamberFlowSide L m T K (0 + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε 3))
              (chamberSingleStepActivity ρ L α bE (L ^ m) (0 + 1) (chamberFlowSide L m T K (0 + 1))
                (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (0 + 1))))
                (depthLogCharge L vK (K - (0 + 1)) ^ p0) μ E.1.1) →
          ‖F‖ ≤
            ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ^ (1 / 4 - 7 * ε) *
              (‖E‖ / Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (1 / 4 - 7 * ε) / 16 +
                2 * ((L : ℝ) ^ (1 / 2 : ℝ) *
                  Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ^ ε)) ∧
      ∀ (μ μ' : ℝ) (E E' : chamberFlowSpace L m T K vK ε α κd (0 + 1)),
          |μ| ≤ Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (3 / 4 - 8 * ε) →
          |μ'| ≤ Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (3 / 4 - 8 * ε) →
          ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (1 / 4 - 7 * ε) →
          ‖E'‖ ≤ Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (1 / 4 - 7 * ε) →
          ∀ F : chamberRealSingleActivitySpace (L * L ^ (0 + 1))
            (L ^ m * chamberFlowSide L m T K (0 + 1)) (L ^ m) (chamberFlowSide L m T K (0 + 1))
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ (0 + 1))
              (L ^ m * chamberFlowSide L m T K (0 + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε 3))
              (chamberSingleStepActivity ρ L α bE (L ^ m) (0 + 1) (chamberFlowSide L m T K (0 + 1))
                (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (0 + 1))))
                (depthLogCharge L vK (K - (0 + 1)) ^ p0) μ E.1.1) →
          ∀ F' : chamberRealSingleActivitySpace (L * L ^ (0 + 1))
            (L ^ m * chamberFlowSide L m T K (0 + 1)) (L ^ m) (chamberFlowSide L m T K (0 + 1))
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F'.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ (0 + 1))
              (L ^ m * chamberFlowSide L m T K (0 + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε 3))
              (chamberSingleStepActivity ρ L α bE (L ^ m) (0 + 1) (chamberFlowSide L m T K (0 + 1))
                (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (0 + 1))))
                (depthLogCharge L vK (K - (0 + 1)) ^ p0) μ' E'.1.1) →
          ‖F - F'‖ ≤
            ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ^ (1 / 4 - 7 * ε) *
              (‖E - E'‖ / Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (1 / 4 - 7 * ε) / 16 +
                ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ^ ε *
                  (|μ - μ'| / Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (3 / 4 - 8 * ε) +
                    ‖E - E'‖ / Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (1 / 4 - 7 * ε))))
    := by
  refine exists_odd_baseScale_chamberFlowStop_hypotheses.elim fun L hL ↦ ?_
  have hLo := hL.1
  have h8 := hL.2.1
  have hw := hL.2.2.1
  have hf := hL.2.2.2.1
  have hwit := hL.2.2.2.2.2
  refine hL.2.2.2.2.1.elim fun bE hbE ↦ ⟨L, hLo, h8, hw, hf, bE, hbE, ?_⟩
  intro _ κd hκd1 hκd2 ε hε hεbar hεα
  refine (exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel_of_rate hρ hρ1 L hLo h8
    hw hα0 hα1 bE hbE hf κd hκd1 hκd2 ε hε hεbar hεα).mono fun m hm p0 ↦ ?_
  refine (hm p0).elim fun ē hē ↦ ?_
  refine (hwit m ε 0 ē hε hē.1).elim fun r h ↦ h.elim fun T h ↦ h.elim fun K h ↦
    h.elim fun vK h ↦ h.elim fun mbar hd ↦ ?_
  have hTt := hd.1
  have hv1 := hd.2.1
  have hr := hd.2.2.2.1
  have hsc := hd.2.2.2.2.1
  have h31 := hd.2.2.2.2.2.1
  have hT := hd.2.2.2.2.2.2.1
  have hK := hd.2.2.2.2.2.2.2.1
  have hmb := hd.2.2.2.2.2.2.2.2.1
  have hst := hd.2.2.2.2.2.2.2.2.2.1
  have hlev := hd.2.2.2.2.2.2.2.2.2.2.2.1
  have hdat := hd.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨r, T, K, vK, mbar, hTt, hv1, hr, hsc, h31, hT, hK, hmb, hlev, hdat,
    hē.2 r T K vK mbar hv1 hr hsc h31 hT hK hmb hst 0 hlev hdat⟩

end EveryRate

end AbelianGauge
