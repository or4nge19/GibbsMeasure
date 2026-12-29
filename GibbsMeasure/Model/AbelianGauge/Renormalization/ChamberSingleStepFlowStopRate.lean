/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSingleStepFlowStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSingleStepFlowLevelsRate

/-!
# The window estimates of the printed step map below the stop, at every decay rate

The levels `k = j + 1 < k_*` of the tuned flow (QED3.tex 31a47c5 l.13672–13673, below the stopping
level `k_*` of prop:rgfl-scales l.13403–13431) carry eq:rgfl-window-estimates (l.13552–13573) in
the form of the premise `hprint` of `chamberTunedFlowPair_spec_of_printed` (TunedPairPrinted) at
every rate `κ` of eq:rg-contraction-polymer-parameters that the print leaves free in its window
(l.10016–10019, `7 κ₀ + 7 ≤ κ ≤ L (κ - 6 κ₀ - 4) - 1`). The statements of
ChamberSingleStepFlowStop are at ONE existential rate. This file states them for EVERY rate:

* `exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel_of_rate`: `hprint` at every
  level below the stop and every rate `κ_d` of the window. Proof: the proof of the one-rate
  statement from `exists_chargeCeiling_chamberFlowLevel_printed_of_rate`
  (ChamberSingleStepFlowLevelsRate);
* `exists_chargeCeiling_norm_chamberFlowStepSucc_le_of_rate`: the size and Lipschitz lines of the
  truncated step map `chamberFlowStepSucc` below the stop at every rate `κ_d`, by ONE application
  of `norm_chamberFlowStepSucc_le_of_printed` to the first.

No carrier statement is edited.

## References

* QED3.tex (31a47c5): §RGFL eq:rgfl-window-estimates (l.13552–13573), prop:rgfl-scales
  (l.13403–13431), the levels of the flow (l.13672–13673), the ceilings (l.13344–13379);
  eq:rg-contraction-polymer-parameters (l.10016–10019).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

section EveryRate

/-- WEAKER than the print, said first: the existential frame (for each rate `κ_d` and each `ε` an
existential `C^F` inside the fixed charge condition, hidden in the proof; an existential threshold
on the exponent `m` of the cube side `L^m`; an existential charge ceiling `ē`, asked of the charge
at the stop: that the print's `e √h ≤ ē₁ ≤ ē₀`, l.13380, l.13415, implies `e_{k_*} ≤ ē` is not
shown; the fixed charge condition and the box radius are entries of the print's ceiling
inventory, l.21094, l.21119); the `‖·‖^x` size clause (l.13574) is not stated; the size line uses
lane C9-B's determinant theorem inside the proof (no determinant premise), on the cornered
convention; the parameter choice
`c_fl L^{-3/8+6ε̄} ≤ 1/16` (l.10187–10188, l.13377) is a hypothesis, and the scale conditions of
eq:rgfl-scale-smallness are hypotheses at `v_K`. READING / OPEN for the contraction part: the
print does not write the contraction on the one-connection space `K_k` on which
eq:rgfl-window-estimates is stated (l.13552–13573); it cites the pair statement
prop:rg-activity-contraction (l.10013–10039, eq:rg-contraction-window l.10032–10036, cited at
l.13579–13581), whose proof (l.10041–10203) is on the pair spaces, and the restriction sentences
(l.8673–8678, l.10037–10038, l.13544–13546); the contraction on `K_k` is that proof read at one
connection. The rate is NOT a weakening here: every rate of the window.

ORDER OF THE BINDERS: the rate `κ_d` first (every rate of the window), then `ε`, then (hidden)
`C^F`, then the threshold on `m`, then `p₀`, then the ceiling `ē` (after the rate, `ε`, `m` and
`p₀`, as the print chooses the charge after the constants and `p₀`, l.13356–13357), then the data
`r, T, K, v_K, m̄`, the level `j` and its level data.

**The premise `hprint` of the tuned pair at the levels below the stop, at EVERY decay rate**
(QED3.tex 31a47c5 eq:rgfl-window-estimates l.13552–13573 at the levels l.13672–13673 with
`k = j + 1 < k_*`, prop:rgfl-scales l.13403–13431): for EVERY rate `κ_d` with
eq:rg-contraction-polymer-parameters (l.10016–10019), every `0 < ε ≤ 1/200` with `1 - ε < α`, every
large `m` and every `p₀` there is a charge ceiling `ē > 0` such that, for all `r, T, K, v_K, m̄`
with the hypotheses of prop:rgfl-scales, `v_K ≥ 1`, `m̄ > 0` (l.13335) and `e_{k_*} ≤ ē`, at every
level `k = j + 1 < k_*` with level data `h` the printed output `chamberSingleStepActivity`
satisfies the premise of `norm_chamberFlowStepSucc_le_of_printed` (the text of `hprint`, with
`κ := κ_d`). THE TEXT IS A COPY (python): the statement is ChamberSingleStepFlowStop L163–314
verbatim except two lines: L163, the name with the suffix `_of_rate`, and L173,
`∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧`, which reads here
`∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →`; the proof is L315–338 with
the elimination of the one-rate flow-level statement and of `C^F` (L316–319) replaced by the
introduction of the rate and `ε` and the elimination of `C^F` from the every-rate flow-level
statement `exists_chargeCeiling_chamberFlowLevel_printed_of_rate` at them.

HYPOTHESES ON `L`, named: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)`, beside the print's odd
`L ≥ 13` (l.13358) with `c_fl L^{-3/8+6/200} ≤ 1/16` and `L^{-5/8} ≤ 1/4` (l.13377–13378): they
follow from the print's condition `c_fl L^{−3/8+6/200} ≤ 1/16` (l.13377)
(`four_pow_le_and_le_rpow_of_flowParameter`). `1 - ε < α` at the levels `≥ 1`,
beside `1 - ε̄ < α < 1` with `ε̄ = 1/200` (l.20874, l.20879) and `0 < ε ≤ 1/200` (l.13374): not
decided against the print. -/
theorem exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧ ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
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
    haveI hd : DecidablePred fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦
        S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he);
      ((∀ (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κd (j + 1)),
          |μ| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
          ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
          ∃ F : chamberRealSingleActivitySpace (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (chamberFlowSide L m T K (j + 1))
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κd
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
                (depthLogCharge L vK (K - (j + 1)) ^ p0) μ E.1.1)) ∧
      (∀ (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κd (j + 1)),
          |μ| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
          ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
          ∀ F : chamberRealSingleActivitySpace (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (chamberFlowSide L m T K (j + 1))
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κd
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
                (depthLogCharge L vK (K - (j + 1)) ^ p0) μ E.1.1) →
          ‖F‖ ≤
            ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (1 / 4 - 7 * ε) *
              (‖E‖ / Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) / 16 +
                2 * ((L : ℝ) ^ (1 / 2 : ℝ) *
                  Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ ε)) ∧
      ∀ (μ μ' : ℝ) (E E' : chamberFlowSpace L m T K vK ε α κd (j + 1)),
          |μ| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
          |μ'| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
          ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
          ‖E'‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
          ∀ F : chamberRealSingleActivitySpace (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (chamberFlowSide L m T K (j + 1))
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κd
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
                (depthLogCharge L vK (K - (j + 1)) ^ p0) μ E.1.1) →
          ∀ F' : chamberRealSingleActivitySpace (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (chamberFlowSide L m T K (j + 1))
            ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κd
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
            F'.1.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ (j + 1))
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
                (depthLogCharge L vK (K - (j + 1)) ^ p0) μ' E'.1.1) →
          ‖F - F'‖ ≤
            ((L : ℝ) ^ (1 / 2 : ℝ) *
                Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (1 / 4 - 7 * ε) *
              (‖E - E'‖ / Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) / 16 +
                ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ ε *
                  (|μ - μ'| / Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) +
                    ‖E - E'‖ / Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε))))
    := by
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  intro κd hκd1 hκd2 ε hε hεbar hα
  refine (exists_chargeCeiling_chamberFlowLevel_printed_of_rate hρ hρ1 L hL hL8 hL2400 hα0 hα1
    (αh := 1 / 2) (by norm_num) (by norm_num) bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).elim
      fun CF hCF ↦ ?_
  refine hCF.mono fun m hm p0 ↦ ?_
  refine hm.elim fun ē hē ↦ ?_
  refine (exists_chargeCeiling_fixedChargeCondition CF hε L (L ^ m)).elim fun ē₂ hē₂ ↦ ?_
  refine (exists_chargeCeiling_rpow_le_exp_neg_rpow p0 hε).elim fun ē₃ hē₃ ↦ ?_
  refine ⟨min ē (min ē₂ ē₃), lt_min hē.1 (lt_min hē₂.1 hē₃.1),
    fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop j hj h ↦ ?_⟩
  have hq : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ min ē (min ē₂ ē₃) :=
    (exp_neg_depthLogCharge_le_of_le_stopLevel (le_trans (by norm_num) hL13) hj.le).trans hstop
  have hq₁ : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ ē := hq.trans (min_le_left _ _)
  have hq₂ : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ ē₂ :=
    hq.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hq₃ : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ ē₃ :=
    hq.trans ((min_le_right _ _).trans (min_le_right _ _))
  exact hē.2 T K vK mbar p0 j h hq₁
    (natCast_pow_mul_sq_neg_log_le_of_lt_stopLevel hL13 hvK hr hscale h31 hT hK hj)
    (hē₂.2 _ (Real.exp_pos _) hq₂)
    (depthMass_pos (lt_of_lt_of_le (by norm_num) hL13) hmbar K).le
    (depthMass_le_one_div_pow_of_succ_le (lt_of_lt_of_le (by norm_num) hL13) hmbar
      (Nat.le_of_succ_le h.2.2.1)) (hē₃.2 _ hq₃)

/-- WEAKER than the print, said first: the existential frame (for each rate `κ_d` and each `ε` an
existential `C^F` inside the fixed charge condition, hidden in the proof; an existential threshold
on the exponent `m` of the cube side `L^m`; an existential charge ceiling `ē`, asked of the charge
at the stop: that the print's `e √h ≤ ē₁ ≤ ē₀`, l.13380, l.13415, implies `e_{k_*} ≤ ē` is not
shown; the fixed charge condition and the box radius are entries of the print's ceiling
inventory, l.21094, l.21119); the `‖·‖^x` size clause (l.13574) is not stated; the size line uses
lane C9-B's determinant theorem inside the proof (no determinant premise), on the cornered
convention; the parameter choice
`c_fl L^{-3/8+6ε̄} ≤ 1/16` (l.10187–10188, l.13377) is a hypothesis, and the scale conditions of
eq:rgfl-scale-smallness are hypotheses at `v_K`. READING / OPEN for the contraction part: the
print does not write the contraction on the one-connection space `K_k` on which
eq:rgfl-window-estimates is stated (l.13552–13573); it cites the pair statement
prop:rg-activity-contraction (l.10013–10039, eq:rg-contraction-window l.10032–10036, cited at
l.13579–13581), whose proof (l.10041–10203) is on the pair spaces, and the restriction sentences
(l.8673–8678, l.10037–10038, l.13544–13546); the contraction on `K_k` is that proof read at one
connection. The rate is NOT a weakening here: every rate of the window.

ORDER OF THE BINDERS: the rate `κ_d` first (every rate of the window), then `ε`, then (hidden)
`C^F`, then the threshold on `m`, then `p₀`, then the ceiling `ē` (after the rate, `ε`, `m` and
`p₀`, as the print chooses the charge after the constants and `p₀`, l.13356–13357), then the data
`r, T, K, v_K, m̄`, the level `j` and its level data.

**The size and Lipschitz lines of the step map below the stop, at EVERY decay rate** (`hΦ`, `hΦ'`
of `chamberTunedFlowPair_spec` at the levels `k = j + 1 < k_*`; QED3.tex 31a47c5
eq:rgfl-window-estimates l.13561–13571): for EVERY rate `κ_d` of the window (l.10016–10019), under
the hypotheses of `exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel_of_rate`, at
every level `k = j + 1 < k_*` with level data `h` the truncated map `chamberFlowStepSucc` at the
rate `κ_d` has, on the unit ball, `‖Φ_k(μ, E)‖ ≤ w'_{k+1}(‖E‖/(16 w_k^E) + 2 e_{k+1}^ε)` and the
Lipschitz line with `e_{k+1} = exp(-v̂_{K-(k+1)})`. THE TEXT IS A COPY (python): the statement is
ChamberSingleStepFlowStop L364–401 verbatim except two lines: L364, the name with the suffix
`_of_rate`, and L374, the same rate line as above; the proof is L402–408 with the elimination of
the one-rate statement (L402–404) replaced by the introduction of the rate and `ε` and the
every-rate statement at them.

HYPOTHESES ON `L`, named: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)`, beside the print's odd
`L ≥ 13` (l.13358) with `c_fl L^{-3/8+6/200} ≤ 1/16` and `L^{-5/8} ≤ 1/4` (l.13377–13378): they
follow from the print's condition `c_fl L^{−3/8+6/200} ≤ 1/16` (l.13377)
(`four_pow_le_and_le_rpow_of_flowParameter`). `1 - ε < α` at the levels `≥ 1`,
beside `1 - ε̄ < α < 1` with `ε̄ = 1/200` (l.20874, l.20879) and `0 < ε ≤ 1/200` (l.13374): not
decided against the print. -/
theorem exists_chargeCeiling_norm_chamberFlowStepSucc_le_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧ ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j, j + 1 < stopLevel L m r T K vK →
      1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
        m + 2 ≤ T + (K - (j + 1 + 1)) →
    (∀ (μ : ℝ) (E : chamberFlowSpace L m T K vK ε α κd (j + 1)),
        |μ| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
        ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
        ‖chamberFlowStepSucc ρ L m T K vK ε α κd bE mbar p0 j μ E‖ ≤
          Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))) ^ (1 / 4 - 7 * ε) *
            (‖E‖ / Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) / 16 +
              2 * Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))) ^ ε)) ∧
      ∀ (μ μ' : ℝ) (E E' : chamberFlowSpace L m T K vK ε α κd (j + 1)),
        |μ| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
        |μ'| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
        ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
        ‖E'‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
        ‖chamberFlowStepSucc ρ L m T K vK ε α κd bE mbar p0 j μ E -
            chamberFlowStepSucc ρ L m T K vK ε α κd bE mbar p0 j μ' E'‖ ≤
          Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))) ^ (1 / 4 - 7 * ε) *
            (‖E - E'‖ / Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) / 16 +
              Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))) ^ ε *
                (|μ - μ'| / Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) +
                  ‖E - E'‖ / Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε))) := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  refine (exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel_of_rate hρ hρ1 L hL hL8
    hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).mono fun m hm p0 ↦ ?_
  refine (hm p0).elim fun ē hē ↦
    ⟨ē, hē.1, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop j hj h ↦ ?_⟩
  exact norm_chamberFlowStepSucc_le_of_printed ρ L m T K vK ε α κd bE mbar p0 j h
    (hē.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop j hj h)

end EveryRate

end AbelianGauge
