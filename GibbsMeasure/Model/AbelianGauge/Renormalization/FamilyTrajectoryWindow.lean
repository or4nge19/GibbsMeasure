/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairContinuation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairAgreeSucc
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowProjectedFamily
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberPairStepMembershipOf
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroStepActivityOf

/-!
# The window line of the pair step at a photon fluctuation family, and the induction

prop:rgfl-continuation (QED3.tex 31a47c5 l.13602–13634) for a trajectory whose step at each level
reads a photon fluctuation family `Z` of `IsWeakenedFluctuationFamily` in the place of the torus's
own: the reference torus is run with the projection of the top system and is bounded by "the
reference torus's own prop:rgfl-continuation" (l.13782–13784, l.13790–13791). The twins:

* `exists_chargeCeiling_chamberFlowPairStepSuccOf_window_of_rate`: the window line of the pair step
  at the levels `k = j + 1 ≥ 1` (source `exists_chargeCeiling_chamberFlowPairStep_window_of_rate`);
* `exists_chargeCeiling_chamberFlowPairStepZeroOf_window_of_rate`: at level zero (source
  `exists_chargeCeiling_chamberFlowPairStepZero_window_of_rate`);
* `chamberFlowPairActivityOf_zero`, `chamberFlowPairActivityOf_succ`: the recursion;
* `norm_chamberFlowPairActivityOf_le_of_window`: the induction of l.13617–13625, a REDUCTION on the
  window line (source `norm_chamberFlowPairActivity_le_of_window`).

Each statement is its source with the step map at the family (`chamberFlowPairStepSuccOf`,
`chamberFlowPairStepZeroOf`, `chamberFlowPairStepOf`) in the place of the torus's own. The family is
bound after the charge ceiling, with the premise that at non-degenerate level data it satisfies
`IsWeakenedFluctuationFamily` at the radii of the step (polydisc radius `(L^m)^{1/54}`, box radius
`v̂_{K-k}^{p₀}`, charge `e_k`, exponent `ε`, Hölder exponent `α`); the ceiling does not depend on
the family. NARROWER THAN THE PRINT: the photon fluctuation family only
(prop:rgcov-projected-system, l.12941–13054, is printed for kernel systems of both kinds); the
fermion families are the torus's own. Nothing here is a claim about a mass gap.

## References

* QED3.tex 31a47c5: l.13566–13588, l.13602–13634, l.13773–13792.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

open scoped ENNReal

namespace AbelianGauge

open Extraction Polymer

section EveryRate

open Classical in
/-- **The window line of the pair step at a photon fluctuation family, at every level `k = j + 1 ≥
1` and every decay rate** (the twin of `exists_chargeCeiling_chamberFlowPairStep_window_of_rate`,
ChamberFlowPairWindow.lean, with the step `chamberFlowPairStepSuccOf` at a family `Z` in the place
of the torus's own; QED3.tex 31a47c5 eq:rgfl-window-estimates l.13566–13568 in the pair norm,
l.13574, the arithmetic of l.13574–13584): for every rate `κ_d` of the window, every
`0 < ε ≤ 1/200` with `1 - ε < α`, every large `m` and every `p₀` there is a charge ceiling `ē > 0`
such that, for all `T, K, v_K, m̄ > 0` and every level `k = j + 1` with `e_k ≤ ē` and the volume
condition, every family `Z` that is a weakened photon fluctuation family at the radii of the step
when the level data are non-degenerate, every real `|ν| ≤ w_k^m` and every `𝓔 ∈ K_k^x` with
`‖𝓔‖ ≤ w_k^E` satisfy `‖Φ_k^x(ν, 𝓔)‖ / w_{k+1}^E ≤ (‖𝓔‖ / w_k^E) / 16 + 2 e_{k+1}^ε`. The ceiling
does not depend on `Z`. WEAKER than the print, as the source: the existential frame (threshold on
`m`, one ceiling per `p₀`), the hypotheses on `L` (`4^8 ≤ L`, `2400 ≤ L^{1/8-3/400}`, the
condition `c_fl L^{-3/8+6/200} ≤ 1/16`) and `1 - ε < α`; only the size line. Proof: the source's,
with the pair step at a family
(`exists_chargeCeiling_pairStepActivityOf_mem_chamberRealActivitySpace_of_rate`) and the ball
identity at a family (`chamberFlowPairStepSuccOf_eq_castSide_of_mem`). -/
theorem exists_chargeCeiling_chamberFlowPairStepSuccOf_window_of_rate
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
      ∀ (T K : ℕ) (vK mbar : ℝ) (j : ℕ), 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ ē →
      ((L ^ m : ℕ) : ℝ) * (-Real.log (Real.exp (-depthLogCharge L vK (K - (j + 1))))) ^ 2 ≤
        ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) →
      ∀ (Z : ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K (j + 1))) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K (j + 1)) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K (j + 1))) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K (j + 1))) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1)))))
          (Fin 3) → ℂ),
      (1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
          m + 2 ≤ T + (K - (j + 1 + 1)) →
        IsWeakenedFluctuationFamily L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1)) bE
          (((L ^ m : ℕ) : ℝ) ^ (1 / 54 : ℝ)) (depthLogCharge L vK (K - (j + 1)) ^ p0)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α Z) →
      ∀ (ν : ℝ) (𝓔 : chamberFlowPairSpace L m T K vK ε α κd (j + 1)),
      |ν| ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) →
      ‖𝓔‖ ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) →
      ‖chamberFlowPairStepSuccOf ρ L m T K vK ε α κd mbar p0 j Z ν 𝓔‖ /
          Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))) ^ (1 / 4 - 7 * ε) ≤
        ‖𝓔‖ / Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) / 16 +
          2 * Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))) ^ ε := by
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1.le
  have hL0' : (0 : ℝ) < L := by linarith
  have hc0 : 0 ≤ 61 * (sizeConst * count₀) :=
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num [sizeConst]) (by unfold count₀; positivity))
  intro κd hκd1 hκd2 ε hε hεbar hα
  have hc : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 11 / 2 * ε) ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1' (by linarith)) hc0).trans
      hLfl
  obtain ⟨γd, -, a', -, -, H⟩ :=
    exists_chargeCeiling_pairStepActivityOf_mem_chamberRealActivitySpace_of_rate hρ hρ1 L hL hL8
      hL2400 hα0 hα1 (αh := 1 / 2) (by norm_num) (by norm_num) bE hbE κd hκd1 hκd2 ε hε hεbar hα
  refine (Filter.eventually_map.1 H).mono fun m hm p0 ↦ ?_
  obtain ⟨ē₁, hē₁, H₁⟩ := @hm ⟨pow_ne_zero m (NeZero.ne L)⟩
  obtain ⟨ē₂, hē₂, H₂⟩ :=
    exists_chargeCeiling_fixedChargeCondition (32 * a' * Real.exp (27 * (κd + 2))) hε L (L ^ m)
  obtain ⟨ē₃, hē₃, H₃⟩ := exists_chargeCeiling_rpow_le_exp_neg_rpow p0 hε
  have hē₄ : 0 < (L : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hL0' _
  refine ⟨min (min ē₁ ē₂) (min ē₃ ((L : ℝ) ^ (-(1 / 2 : ℝ)))),
    lt_min (lt_min hē₁ hē₂) (lt_min hē₃ hē₄), fun T K vK mbar j hmbar hq hvol Z hZ ν 𝓔 hν h𝓔 ↦ ?_⟩
  have he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
  have hw0' : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))) ^ (1 / 4 - 7 * ε) :=
    Real.rpow_pos_of_pos (Real.exp_pos _) _
  by_cases h : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
      m + 2 ≤ T + (K - (j + 1 + 1))
  swap
  · have h0 : chamberFlowPairStepSuccOf ρ L m T K vK ε α κd mbar p0 j Z ν 𝓔 = 0 := by
      unfold chamberFlowPairStepSuccOf
      exact dite_eq_right_of_eq_false (eq_false h)
    rw [h0, norm_zero, zero_div]
    positivity
  have hq₁ : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ ē₁ :=
    hq.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hq₂ : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ ē₂ :=
    hq.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hq₃ : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ ē₃ :=
    hq.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hq₄ : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ (L : ℝ) ^ (-(1 / 2 : ℝ)) :=
    hq.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h13 : 13 * L ≤ chamberFlowSide L m T K (j + 1) :=
    thirteen_mul_le_chamberFlowSide hL13 h.2.2.1 h.2.2.2
  have hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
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
  have hfi := chamberFlowSpace.fact_weight_pos L m T K vK ε j
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1))) :=
    mul_pos (Real.rpow_pos_of_pos hL0' _) he
  have hν4 : |ν| ≤ 4 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) :=
    hν.trans (le_mul_of_one_le_left (Real.rpow_nonneg he.le _) (by norm_num))
  have h𝓔4 : ‖𝓔‖ ≤ 4 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) :=
    h𝓔.trans (le_mul_of_one_le_left (Real.rpow_nonneg he.le _) (by norm_num))
  have hEB := chamberRealActivitySpace.activityNorm_le_ofReal_of_norm_le he 𝓔
    ((chamberFlowPairSpace.norm_succ_eq L m T K vK ε α κd j 𝓔).symm.trans_le h𝓔4)
  obtain ⟨F, hFmem, hFeq, hFn⟩ := H₁ (Real.exp (-depthLogCharge L vK (K - (j + 1)))) he hq₁
    (32 * a' * Real.exp (27 * (κd + 2))) 0 0 le_rfl le_rfl (H₂ _ he hq₂) (k := j + 1)
    (K' := chamberFlowSide L m T K (j + 1)) (depthMass L mbar K)
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
    (depthLogCharge L vK (K - (j + 1)) ^ p0) (by omega) hL.pow h13 hvol
    (depthMass_pos hL1 hmbar K).le (depthMass_le_one_div_pow_of_succ_le hL1 hmbar (by omega))
    (H₃ _ hq₃) (fun _ ↦ exp_I_mul_ofReal_mul_ofReal_pi_div he.ne') Z (hZ h) ν 𝓔.1.1
    𝓔.2.2
    (mem_realActivitySpace.1 𝓔.2.1) hEB hν4
  have hball := chamberFlowPairStepSuccOf_eq_castSide_of_mem ρ L m T K vK ε α κd mbar p0 j Z ν
    𝓔 h ⟨F, hFmem⟩ hFeq hν4 h𝓔4
  have hn : ‖chamberFlowPairStepSuccOf ρ L m T K vK ε α κd mbar p0 j Z ν 𝓔‖ =
      (activityNorm (fun g : ActivityLeg (L * L ^ (j + 1) * (L ^ m *
          chamberFlowSide L m T K (j + 1))) (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1) κd (size (chamberFlowSide L m T K (j + 1))) Set.univ
        F.1).toReal :=
    ((congrArg norm hball).trans (chamberRealActivitySpace.norm_castSide _ _ _ _ _)).trans
      (chamberRealActivitySpace.norm_eq_activityNorm he' ⟨F, hFmem⟩)
  have hEn : ‖𝓔‖ = (activityNorm (fun g ↦ activityLegWeight
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ))
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε)) (ofLex g).1) κd
      (size (L * chamberFlowSide L m T K (j + 1))) Set.univ 𝓔.1.1).toReal :=
    (chamberFlowPairSpace.norm_succ_eq L m T K vK ε α κd j 𝓔).trans
      (chamberRealActivitySpace.norm_eq_activityNorm he _)
  have hLq : (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ 1 := by
    calc (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))
        ≤ (L : ℝ) ^ (1 / 2 : ℝ) * (L : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hq₄ (Real.rpow_nonneg hL0'.le _)
      _ = 1 := by rw [← Real.rpow_add hL0', add_neg_cancel, Real.rpow_zero]
  have hs : K - (j + 1) = K - (j + 1 + 1) + 1 := by omega
  have hrun : (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1))) =
      Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))) := by
    rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1 + 1)),
      Real.sqrt_eq_rpow, mul_comm]
  have hwin := toReal_le_window_of_le_contraction_add he hL1' hLq hε.le (by linarith) hc0 hc
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEB) hFn
  rw [div_le_iff₀ hw0', hn, hEn, ← hrun]
  exact hwin.trans_eq (mul_comm _ _)

open Classical in
/-- **The window line of the pair step at a photon fluctuation family at level zero, at every
decay rate** (the twin of `exists_chargeCeiling_chamberFlowPairStepZero_window_of_rate`,
ChamberFlowPairContinuation.lean, with the step `chamberFlowPairStepZeroOf` at a family `Z` in the
place of the torus's own; QED3.tex 31a47c5 eq:rgfl-window-estimates l.13566–13568 in the pair norm,
l.13574, at `j = 0` with `E = 0`, l.13587–13588): for every rate `κ_d` of the window, every
`0 < ε ≤ 1/200`, every large `m` and every `p₀` there is a charge ceiling `ē > 0` such that, for all
`T, K, v_K, m̄ > 0` with `e_0 ≤ ē` and the volume condition at level zero, every family `Z` that is
a weakened photon fluctuation family at level zero at the radii of the step when the level data are
non-degenerate, and every real `|ν| ≤ w_0^m`: `‖Φ_0^x(ν, 0)‖ / w_1^E ≤ 0 / 16 + 2 e_1^ε`. The
ceiling does not depend on `Z`; the hypothesis `α < 1` of the source is not used and is dropped.
WEAKER than the print, as the source: the existential frame and the hypothesis `4^8 ≤ L`; only the
size line. Proof: the source's, with the level-zero pair step at a family
(`exists_chargeCeiling_levelZeroStepActivityOf_mem_chamberRealActivitySpace`) and the ball identity
at a family (`chamberFlowPairStepZeroOf_eq_castSide_of_mem`). -/
theorem exists_chargeCeiling_chamberFlowPairStepZeroOf_window_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    {α : ℝ} (hα0 : 0 ≤ α) {κb : Type*} [Fintype κb]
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
      ∀ (Z : ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K 0)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K 0) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K 0)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K 0)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
          (Fin 3) → ℂ),
      (1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1)) →
        IsWeakenedFluctuationFamily L 0 (L ^ m) (chamberFlowSide L m T K 0) bE
          (((L ^ m : ℕ) : ℝ) ^ (1 / 54 : ℝ)) (depthLogCharge L vK K ^ p0)
          (Real.exp (-depthLogCharge L vK K)) ε α Z) →
      ∀ (ν : ℝ) (𝓔 : chamberFlowPairSpace L m T K vK ε α κd 0),
      |ν| ≤ Real.exp (-depthLogCharge L vK (K - 0)) ^ (3 / 4 - 8 * ε) →
      ‖𝓔‖ ≤ Real.exp (-depthLogCharge L vK (K - 0)) ^ (1 / 4 - 7 * ε) →
      ‖chamberFlowPairStepZeroOf ρ L m T K vK ε α κd mbar p0 Z ν‖ /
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
    exists_chargeCeiling_levelZeroStepActivityOf_mem_chamberRealActivitySpace ρ hρ hρ1 hκd1 L hL
      hL5 hκd2 hα0 hbE hε hεbar (αh := 1 / 2) (by norm_num) (by norm_num)
  refine (Filter.eventually_map.1 H).mono fun m hm p0 ↦ ?_
  obtain ⟨ē₁, hē₁, H₁⟩ := @hm ⟨pow_ne_zero m (NeZero.ne L)⟩ p0
  obtain ⟨ē₂, hē₂, H₂⟩ :=
    exists_chargeCeiling_fixedChargeCondition (32 * a' * Real.exp (27 * (κd + 2))) hε L (L ^ m)
  have hē₄ : 0 < (L : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hL0' _
  refine ⟨min (min ē₁ ē₂) ((L : ℝ) ^ (-(1 / 2 : ℝ))), lt_min (lt_min hē₁ hē₂) hē₄,
    fun T K vK mbar hmbar hq hvol Z hZ ν 𝓔 hν h𝓔 ↦ ?_⟩
  have hw0' : 0 < Real.exp (-depthLogCharge L vK (K - (0 + 1))) ^ (1 / 4 - 7 * ε) :=
    Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hE0 : ‖𝓔‖ = 0 := by
    rw [chamberFlowPairSpace.eq_zero_of_level_zero L m T K vK ε α κd 𝓔, norm_zero]
  by_cases h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1))
  swap
  · have h0 : chamberFlowPairStepZeroOf ρ L m T K vK ε α κd mbar p0 Z ν = 0 := by
      unfold chamberFlowPairStepZeroOf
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
  have hZ' : IsWeakenedFluctuationFamily L 0 (L ^ m) (chamberFlowSide L m T K 0) bE
      (((L ^ m : ℕ) : ℝ) ^ (1 / 54 : ℝ)) ((-Real.log (Real.exp (-depthLogCharge L vK K))) ^ p0)
      (Real.exp (-depthLogCharge L vK K)) ε α Z := by
    rw [Real.log_exp, neg_neg]
    exact hZ h
  obtain ⟨F, hFmem, hFeq, hFn⟩ := H₁ (Real.exp (-depthLogCharge L vK K)) he hq₁
    (32 * a' * Real.exp (27 * (κd + 2))) 0 0 le_rfl le_rfl (H₂ _ he hq₂)
    (chamberFlowSide L m T K 0) Z hZ' (depthMass L mbar K) (depthMass_pos hL1 hmbar K).le hm1 h13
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
  have hball := chamberFlowPairStepZeroOf_eq_castSide_of_mem ρ L m T K vK ε α κd mbar p0 Z ν h
    ⟨F, hFmem⟩ hFeq hν4
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K) :=
    mul_pos (Real.rpow_pos_of_pos hL0' _) he
  have hn : ‖chamberFlowPairStepZeroOf ρ L m T K vK ε α κd mbar p0 Z ν‖ = _ :=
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

end EveryRate

section Continuation

variable (ρ : ℝ) (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ) {κb : Type*} [Fintype κb]
  (mbar p0 : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]

/-- `𝓔_0 = 0` for the pair trajectory at a sequence of photon fluctuation families (QED3.tex
31a47c5 l.13524). -/
theorem chamberFlowPairActivityOf_zero
    (Z : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ)
    (μ : ℕ → ℝ) : chamberFlowPairActivityOf ρ L m T K vK ε α κ mbar p0 Z μ 0 = 0 :=
  rfl

/-- `𝓔_{j+1} = Φ_j^x(μ_j, 𝓔_j)` for the pair trajectory at a sequence of photon fluctuation
families, the step map of level `j` at `Z j` (QED3.tex 31a47c5 eq:rgfl-slot-recursion
l.13536–13540). -/
theorem chamberFlowPairActivityOf_succ
    (Z : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ)
    (μ : ℕ → ℝ) (j : ℕ) :
    chamberFlowPairActivityOf ρ L m T K vK ε α κ mbar p0 Z μ (j + 1) =
      chamberFlowPairStepOf ρ L m T K vK ε α κ mbar p0 Z j (μ j)
        (chamberFlowPairActivityOf ρ L m T K vK ε α κ mbar p0 Z μ j) :=
  rfl

/-- REDUCTION on the pair window line `hΦ`, named first: PREMISE `hΦ` is the second line of
eq:rgfl-window-estimates (QED3.tex 31a47c5 l.13566–13568) in the pair norm (l.13574) for the step
maps `chamberFlowPairStepOf` at the sequence `Z` at every level `i < t`, on the unit ball. At
families of `IsWeakenedFluctuationFamily` it is a theorem below one ceiling:
`exists_chargeCeiling_chamberFlowPairStepZeroOf_window_of_rate` at `i = 0` and
`exists_chargeCeiling_chamberFlowPairStepSuccOf_window_of_rate` at `i ≥ 1`. WEAKER than the print,
as the source (`norm_chamberFlowPairActivity_le_of_window`, ChamberFlowPairStep.lean): the first
inequality `‖E_j‖_j ≤ ‖𝓔_j‖_j^x` of eq:rgfl-activity-bound is not stated; `4 e_i^ε ≤ 1` is a
hypothesis; the stop `t` is any level `t ≤ K`. GENERALISATION: every mass sequence `μ` with
`|μ_i| ≤ w_i^m` for `i < t`.

**prop:rgfl-continuation, eq:rgfl-activity-bound, at a sequence of photon fluctuation families**
(QED3.tex 31a47c5 l.13602–13610, proof l.13617–13625): for every `j ≤ t` the pair trajectory
`𝓔_j = chamberFlowPairActivityOf Z μ j` obeys `‖𝓔_j‖ ≤ (32/15) e_j^ε w_j^E ≤ 4 e_j^{1/4-6ε} ≤
w_j^E`. Proof: the source's induction with the recursion at `Z`. -/
theorem norm_chamberFlowPairActivityOf_le_of_window
    (Z : ∀ j : ℕ,
      ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
          NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
        ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
          (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ)
    (μ : ℕ → ℝ) {t : ℕ} (htK : t ≤ K)
    (hε : 0 ≤ ε)
    (hΦ : ∀ i < t, ∀ (ν : ℝ) (𝓔 : chamberFlowPairSpace L m T K vK ε α κ i),
      |ν| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε) →
      ‖𝓔‖ ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε) →
      ‖chamberFlowPairStepOf ρ L m T K vK ε α κ mbar p0 Z i ν 𝓔‖ /
          Real.exp (-depthLogCharge L vK (K - (i + 1))) ^ (1 / 4 - 7 * ε) ≤
        ‖𝓔‖ / Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε) / 16 +
          2 * Real.exp (-depthLogCharge L vK (K - (i + 1))) ^ ε)
    (hμ : ∀ i < t, |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
    (h4 : ∀ i ≤ t, 4 * Real.exp (-depthLogCharge L vK (K - i)) ^ ε ≤ 1) :
    ∀ j ≤ t,
      ‖chamberFlowPairActivityOf ρ L m T K vK ε α κ mbar p0 Z μ j‖ ≤
          32 / 15 * Real.exp (-depthLogCharge L vK (K - j)) ^ ε *
            Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) ∧
        32 / 15 * Real.exp (-depthLogCharge L vK (K - j)) ^ ε *
            Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) ≤
          4 * Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε) ∧
        4 * Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε) ≤
          Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) := by
  have hepos : ∀ i, 0 < Real.exp (-depthLogCharge L vK (K - i)) := fun i ↦ Real.exp_pos _
  have hwpos : ∀ i, 0 < Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε) :=
    fun i ↦ Real.rpow_pos_of_pos (hepos i) _
  have hmono : ∀ i < t, Real.exp (-depthLogCharge L vK (K - i)) ^ ε ≤
      Real.exp (-depthLogCharge L vK (K - (i + 1))) ^ ε := fun i hi ↦
    Real.rpow_le_rpow (hepos i).le (exp_neg_depthLogCharge_le_succ (by omega)) hε
  have key : ∀ j ≤ t, ∀ i ≤ j,
      ‖chamberFlowPairActivityOf ρ L m T K vK ε α κ mbar p0 Z μ i‖ /
          Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε) ≤
        32 / 15 * Real.exp (-depthLogCharge L vK (K - i)) ^ ε := by
    intro j hj
    induction j with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := by omega
      rw [chamberFlowPairActivityOf_zero, norm_zero, zero_div]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (hepos 0).le _)
    | succ j ih =>
      have ih' := ih (by omega)
      have hstep : ∀ i < j + 1,
          ‖chamberFlowPairActivityOf ρ L m T K vK ε α κ mbar p0 Z μ (i + 1)‖ /
              Real.exp (-depthLogCharge L vK (K - (i + 1))) ^ (1 / 4 - 7 * ε) ≤
            ‖chamberFlowPairActivityOf ρ L m T K vK ε α κ mbar p0 Z μ i‖ /
                Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε) / 16 +
              2 * Real.exp (-depthLogCharge L vK (K - (i + 1))) ^ ε := by
        intro i hi
        have hA := ih' i (by omega)
        have h4i := h4 i (by omega)
        have hball : ‖chamberFlowPairActivityOf ρ L m T K vK ε α κ mbar p0 Z μ i‖ ≤
            Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε) :=
          (div_le_one (hwpos i)).1 (by linarith)
        rw [chamberFlowPairActivityOf_succ]
        exact hΦ i (by omega) (μ i) _ (hμ i (by omega)) hball
      have H := tunedActivity_le
        (A := fun i ↦ ‖chamberFlowPairActivityOf ρ L m T K vK ε α κ mbar p0 Z μ i‖ /
          Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
        (κ := fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ ε) (t := j + 1)
        (by simp only [chamberFlowPairActivityOf_zero, norm_zero, zero_div])
        (Real.rpow_nonneg (hepos 0).le _) (fun i hi ↦ hmono i (by omega)) hstep
      exact fun i hi ↦ H i hi
  intro j hj
  have hA := key j hj j le_rfl
  have hw := hwpos j
  have he := hepos j
  have ha : 0 ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ ε := Real.rpow_nonneg he.le _
  have hsplit : Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε) =
      Real.exp (-depthLogCharge L vK (K - j)) ^ ε *
        Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) := by
    rw [← Real.rpow_add he]
    ring_nf
  have haw : 0 ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ ε *
      Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) := mul_nonneg ha hw.le
  refine ⟨?_, ?_, ?_⟩
  · have h := (div_le_iff₀ hw).1 hA
    linarith
  · rw [hsplit]
    linarith
  · rw [hsplit]
    have h4w := mul_le_mul_of_nonneg_right (h4 j hj) hw.le
    linarith

end Continuation

end AbelianGauge
