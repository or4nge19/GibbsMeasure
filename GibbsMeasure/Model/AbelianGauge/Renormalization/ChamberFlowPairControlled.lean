/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowBlockFactor
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairProducedTuned
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairMember

/-!
# The produced trajectory from the tuned initial pair is controlled, with the tuned bounds

QED3.tex 31a47c5 thm:rgfl-terminal-zero-pair (l.13646–13667) with "controlled" (l.13547–13550), at
the produced data of the tuned initial pair, in one statement:

* `exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate`: the produced pairs and vacua
  are the tuned ones up to the stop, `m_{k_*} = 0` and `ε^v_{k_*} = 0`, the bounds
  eq:rgfl-tuned-bounds and the backward vacuum eq:rgfl-backward-vacuum at the produced data, and
  no step below the stop is truncated (the carrier's unit ball, inside the print's
  `Ball_j^x(4)`); on `L` only oddness, `L ≠ 0` and the print's parameter choice (l.13377).

No carrier statement is edited.

## References

* QED3.tex (31a47c5): eq:rg-windows (l.8680–8689), the parameter choice (l.13374–13378), the
  trajectory (l.13520–13550), thm:rgfl-terminal-zero-pair (l.13646–13733).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

open Classical in
/-- WEAKER than the print, said first: the frame of
`exists_chargeCeiling_chamberFlowPairProduced_eq_tunedFlowMass_of_rate` (for each rate `κ_d` of
the window and each `ε`, an existential threshold on the exponent `m` of the cube side `L^m`, and
for each `p₀` a charge ceiling `ē` asked of `e_{k_*}`; the hypotheses of prop:rgfl-scales at
`v_K`, `m̄ > 0`, `p₀ ≥ 1`, `c ≥ c_fl` and the charge condition
`(c + 2) e_{k_*}^ε ≤ (1 - L^{-ε/2})/16` are hypotheses) stands in place of the print's
`R ∈ 𝒯(e)` and `N ≥ N_min(R, e)` (l.13648); that the print's conditions on `R` imply these
hypotheses is not shown. The vacuum bound holds at every such `c`; at `c = c_fl` it is the
print's. The step maps are the carrier's truncated ones and the extractions are real parts.

CONTROLLED IN THE CARRIER'S SENSE, the stronger one: the print's trajectory exists up to a level
if every preceding `(m_j, 𝓔_j)` lies in `Ball_j^x(4)`, that is `|m_j| ≤ 4 w_j^m` and
`‖𝓔_j‖_j^x ≤ 4 w_j^E` (l.13547–13548; the ball l.8680–8689, at level zero `𝓔_0 = 0`). Here
every level `i < k_*` has `‖𝓔_i‖ ≤ w_i^E` and `|m_i| ≤ w_i^m / 8`, inside `Ball_i^x(4)`, and the
member condition of the carrier's truncated step holds there, so no step below the stop is
truncated.

**thm:rgfl-terminal-zero-pair, its clauses at the produced data, with "controlled"**
(QED3.tex 31a47c5 l.13648–13667, l.13547–13550): with `m_j`, `E_j` the tuned masses and
activities and `v_j` the tuned vacua of the fixed point at the stop `t = k_*`, and `μ` the
produced masses from `m_in = m_0`:
(0) the initial pair is the carrier's tuned pair `(m_0, v_0)`, a real pair;
(1) the produced pairs are `(m_j, 𝓔_j(m))` and (2) the produced vacua from `ε^v_in = v_0` are
`v_j`, for `j ≤ k_*`;
(3) `m_{k_*} = 0` and `ε^v_{k_*} = 0` (l.13650–13651);
(4) `E_{j+1}` is the restriction of the produced `𝓔_{j+1}` to `𝒞 = 0`, `j + 1 ≤ k_*`;
(5) eq:rgfl-tuned-bounds (l.13653–13659) at the produced data, `j ≤ k_*`:
`|m_j| ≤ w_j^m / 8`, `‖E_j‖ ≤ ‖𝓔_j‖ ≤ 4 e_j^{1/4-6ε}`, `|ε^v_j| ≤ 5 c e_j^{1/4-6ε}`;
(6) eq:rgfl-backward-vacuum (l.13660–13666) for the produced vacua, with the sources at `E_i`;
(7) (i)–(iii) of `exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate` along `μ`,
whose trajectory `chamberFlowPairActivity … μ` is the produced one at every level
(`chamberFlowPairActivity_chamberFlowPairProduced`).
Proof: that statement, `exists_chargeCeiling_chamberFlowPairProduced_eq_tunedFlowMass_of_rate`,
`exists_chargeCeiling_chamberTunedFlowPair_spec_of_printed_zero_of_rate` (its level-zero premise
by `exists_chargeCeiling_chamberFlowLevelZero_printed_of_rate`) and
`exists_chargeCeiling_tunedFlowActivity_eq_restrictZero_of_rate`, with the two further bounds on
`L` from `four_pow_le_and_le_rpow_of_flowParameter`; the smallest of the five ceilings. ORDER OF
THE BINDERS: as in the produced-tuned identification. -/
theorem exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar c : ℝ) (e : ℕ → ℝ),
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
    let μ := fun i ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 (mj 0) i).1
    chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r = (mj 0, v 0) ∧
      (∀ j ≤ t, chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 (mj 0) j =
        (mj j, chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 mj j)) ∧
      (∀ j ≤ t, chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 (mj 0) (v 0) j = v j) ∧
      μ t = 0 ∧ chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 (mj 0) (v 0) t = 0 ∧
      (∀ j, j + 1 ≤ t → (Ej (j + 1)).1.1 = restrictZeroFamily _ _
        (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 (mj 0) (j + 1)).2.1.1) ∧
      (∀ j ≤ t, |μ j| ≤ 1 / 8 * e j ^ (3 / 4 - 8 * ε) ∧
        ‖Ej j‖ ≤ ‖(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 (mj 0) j).2‖ ∧
        ‖(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 (mj 0) j).2‖ ≤
          4 * e j ^ (1 / 4 - 6 * ε) ∧
        |chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 (mj 0) (v 0) j| ≤
          5 * c * e j ^ (1 / 4 - 6 * ε)) ∧
      (∀ j ≤ t, chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 (mj 0) (v 0) j =
        -∑ i ∈ Finset.Ico j t, (((L : ℝ) ^ 3)⁻¹) ^ (i - j) *
          (chamberFlowVacuum L m T K vK ε α κd i (Ej i) +
            sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K i)
              (depthLogCharge L vK (K - i) ^ p0))) ∧
      (∀ i < stopLevel L m r T K vK,
        ‖chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ i‖ ≤
            Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε) ∧
          1 < L ∧ 0 < depthLogCharge L vK (K - i) ∧ i + 1 ≤ K ∧ m + 2 ≤ T + (K - (i + 1))) ∧
      (0 < stopLevel L m r T K vK →
      ∀ h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1)),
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
        ∃ F : chamberRealActivitySpace (L * L ^ 0)
          (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (chamberFlowSide L m T K 0)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α κd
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
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ 0 : ℂ)
                (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
                (depthLogCharge L vK K ^ p0)
                (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                    (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                  activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                    (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0)) Y ζ) ∧
      chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (0 + 1) =
      chamberRealActivitySpace.castSide (by ring)
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K = K - (0 + 1) + 1 := by omega
          rw [show depthLogCharge L vK K = depthLogCharge L vK (K - (0 + 1) + 1) by rw [← hs],
            ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (0 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        F) ∧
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
        ∃ F : chamberRealActivitySpace (L * L ^ (j + 1))
          (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (chamberFlowSide L m T K (j + 1))
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κd
          ((L : ℝ) * ((L ^ m : ℕ) : ℝ)),
          F.1.1 = restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
              (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
              (-1 + 3 * ε)))
            (fun Y ζ ↦
              chamberContraction (rfl : L ^ m * chamberFlowSide L m T K (j + 1) =
                  L ^ m * chamberFlowSide L m T K (j + 1))
                (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
                (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
                (polymerLiftSign (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)))
                (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
                (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ
                  (j + 1)).1.1) Y ζ +
              reblockFamily (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
                (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T K (j + 1))))
                (chamberLegScaling
                  (show L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) =
                    L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) by ring)
                  (show L ^ (j + 1) * L ^ m ≤ L * L ^ (j + 1) * L ^ m by
                    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                (connectionScale L (L ^ (j + 1)) (L ^ m * chamberFlowSide L m T K (j + 1)))
                (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ
                    (ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                      (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                  (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                    (chamberFlowSide L m T K (j + 1)) (j + 1) (depthMass L mbar K)
                    (Real.exp (-depthLogCharge L vK (K - (j + 1))))
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))) X ζ)) Y ζ +
              chamberScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE (L ^ m) (j + 1)
                (chamberFlowSide L m T K (j + 1)) (depthMass L mbar K)
                (Real.exp (-depthLogCharge L vK (K - (j + 1))))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
                (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
                (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
                (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
                (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
                    Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
                  (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
                  (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
                (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
                (coarseTransportMap (ZMod.torusCast _) L (j + 1)
                  (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
                (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
                (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (μ (j + 1) : ℂ)
                  (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1 Y ζ) ∧
      chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1 + 1) =
      chamberRealActivitySpace.castSide (pow_succ' L (j + 1)).symm
        (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
        (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
        (by
          have hs : K - (j + 1) = K - (j + 1 + 1) + 1 := by omega
          rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1 + 1)),
            Real.sqrt_eq_rpow, mul_comm])
        F := by
  have hLL := four_pow_le_and_le_rpow_of_flowParameter hLfl
  intro κd hκd1 hκd2 ε hε hεbar hα
  refine ((((exists_chargeCeiling_chamberFlowPairProduced_eq_tunedFlowMass_of_rate hρ hρ1 L hL
      hLL.1 hLL.2 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).and
    (exists_chargeCeiling_chamberFlowLevelZero_printed_of_rate hρ hρ1 L hL hLL.1 hα0 hα1 bE hbE
      κd hκd1 hκd2 ε hε hεbar)).and
    ((exists_chargeCeiling_chamberTunedFlowPair_spec_of_printed_zero_of_rate hρ hρ1 L hL hLL.1
      hLL.2 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).and
    (exists_chargeCeiling_tunedFlowActivity_eq_restrictZero_of_rate hρ hρ1 L hL hLL.1 hLL.2 hα0
      hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα))).and
    (exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate hρ hρ1 L hL hLL.1 hLL.2
      hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα)).mono fun m hm p0 ↦ ?_
  refine (hm.1.1.1 p0).elim fun ē₀ h₀ ↦ (hm.1.1.2 p0).elim fun ē₁ h₁ ↦
    (hm.1.2.1 p0).elim fun ē₂ h₂ ↦ (hm.1.2.2 p0).elim fun ē₃ h₃ ↦
      (hm.2 p0).elim fun ē₄ h₄ ↦ ?_
  refine ⟨min (min (min ē₀ ē₁) (min ē₂ ē₃)) ē₄,
    lt_min (lt_min (lt_min h₀.1 h₁.1) (lt_min h₂.1 h₃.1)) h₄.1,
    fun r T K vK mbar c e he hcharge hvK hr hscale h31 hT hK hc hp0 hmbar hstop ↦ ?_⟩
  have hej : ∀ j, e j = Real.exp (-depthLogCharge L vK (K - j)) := fun j ↦ congrFun he j
  have hs₀ : e (stopLevel L m r T K vK) ≤ ē₀ :=
    hstop.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hs₁ : e (stopLevel L m r T K vK) ≤ ē₁ :=
    hstop.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hs₂ : e (stopLevel L m r T K vK) ≤ ē₂ :=
    hstop.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs₃ : e (stopLevel L m r T K vK) ≤ ē₃ :=
    hstop.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hs₄ : e (stopLevel L m r T K vK) ≤ ē₄ := hstop.trans (min_le_right _ _)
  have hvK1 : 1 ≤ vK := le_trans (by norm_num) hvK
  have hP187 := h₀.2 r T K vK mbar c e he hcharge hvK hr hscale h31 hT hK hc hp0 hmbar hs₀
  have hR := h₃.2 r T K vK mbar c e he hcharge hvK hr hscale h31 hT hK hc hp0 hmbar hs₃
  have hspec := h₂.2 r T K vK mbar c e
    (h₁.2 r T K vK mbar hvK1 hr hscale h31 hT hK hmbar ((hej _).symm.trans_le hs₁))
    he hcharge hvK hr hscale h31 hT hK hc hp0 hmbar hs₂
  have HM := h₄.2 r T K vK mbar hvK1 hr hscale h31 hT hK hmbar ((hej _).symm.trans_le hs₄)
  intro t mj Ej v μ
  have hP : ∀ j ≤ t, chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 (mj 0) j =
      (mj j, chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 mj j) := hP187.1
  have hV : ∀ j ≤ t,
      chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 (mj 0) (v 0) j = v j := hP187.2.1
  have hfst : ∀ j ≤ t, μ j = mj j := fun j hj ↦ congrArg Prod.fst (hP j hj)
  have hsnd : ∀ j ≤ t, (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 (mj 0) j).2 =
      chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 mj j :=
    fun j hj ↦ congrArg Prod.snd (hP j hj)
  have hμ : ∀ i < stopLevel L m r T K vK,
      |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε) := fun i hi ↦
    (congrArg abs (hfst i hi.le)).le.trans ((hspec.2.2.2.2.2 i hi.le).1.trans (by
      rw [hej i]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Real.exp_pos _).le _) (by norm_num)))
  refine ⟨hspec.1, hP, hV, hP187.2.2.1, hP187.2.2.2, fun j hj ↦ ?_, fun j hj ↦ ?_,
    fun j hj ↦ hV j hj, HM μ hμ⟩
  · rw [hsnd (j + 1) hj]
    exact hR.1 j hj
  · rw [hfst j hj, hsnd j hj, hV j hj]
    exact ⟨(hspec.2.2.2.2.2 j hj).1, (hR.2 j hj).1,
      ((hR.2 j hj).2.1.trans (hR.2 j hj).2.2.1).trans_eq (by rw [hej j]),
      (hspec.2.2.2.2.2 j hj).2.2⟩

end AbelianGauge
