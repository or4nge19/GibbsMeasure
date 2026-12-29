/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSingleStepFlowLevels
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSingleStepWindowWitness
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StoppingScaleRanges
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairPrinted
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The window estimates of the printed step map below the stop of the tuned flow

The levels `k = j + 1 < k_*` of the tuned flow (QED3.tex 31a47c5 l.13672–13673, below the stopping
level `k_* = stopLevel` of prop:rgfl-scales l.13403–13431) carry the window estimates
eq:rgfl-window-estimates (l.13552–13573) of the printed step map in the form of the premise
`hprint` of `chamberTunedFlowPair_spec_of_printed` (TunedPairPrinted), at ONE decay rate. The
per-level hypotheses of `exists_chargeCeiling_chamberFlowLevel_printed` are discharged at the flow
data:

* `exp_neg_depthLogCharge_le_of_le_stopLevel`: every charge `e_k`, `k ≤ k_*`, is at most the charge
  `e_*` at the stop (the charge hypothesis becomes one hypothesis at the stop);
* `natCast_pow_mul_sq_neg_log_le_of_lt_stopLevel`: the volume condition `M v_k² ≤ L M K'_k` of the
  determinant term below the stop (`sq_depthLogCharge_le_unitSide`, prop:rgfl-scales);
* `depthMass_le_one_div_pow_of_succ_le`: the bare unit-mesh mass `μ̂_K = m̄ h L^{-K}` is at most
  `L^{-k}` (`m̄ > 0`, l.13335);
* `exists_chargeCeiling_rpow_le_exp_neg_rpow`: the box radius `v^{p₀} ≤ e^{εv/4}` below a ceiling;
  with `exists_chargeCeiling_fixedChargeCondition` (the fixed charge condition l.12689–12691 below a
  ceiling) both become conditions on the charge ceiling, which the print chooses after the
  constants and `p₀` (l.6250–6252, l.13356–13357, l.21146–21148);
* `exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel`: `hprint` at every level below
  the stop, for every large `m` and every `p₀`, with the charge at the stop below one ceiling;
* `exists_chargeCeiling_norm_chamberFlowStepSucc_le`: the size and Lipschitz lines of the truncated
  step map `chamberFlowStepSucc` below the stop (`hΦ`, `hΦ'` of `chamberTunedFlowPair_spec`), by ONE
  application of `norm_chamberFlowStepSucc_le_of_printed`.

## References

* QED3.tex (31a47c5): §RGFL eq:rgfl-window-estimates (l.13552–13573), prop:rgfl-scales
  (l.13403–13431), the levels of the flow (l.13672–13673), the ceilings (l.13344–13379).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

section Stop

/-- **The charges below the stop are at most the charge at the stop** (QED3.tex 31a47c5
eq:rgfl-scale-ranges l.13415, `e_j ≤ e_*`): for `k ≤ k_*`, `exp(-v̂_{K-k}) ≤ exp(-v̂_{K-k_*})`. -/
theorem exp_neg_depthLogCharge_le_of_le_stopLevel {L m r T K : ℕ} {vK : ℝ} (hL : 1 ≤ L) {k : ℕ}
    (hk : k ≤ stopLevel L m r T K vK) :
    Real.exp (-depthLogCharge L vK (K - k)) ≤
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) :=
  exp_neg_depthLogCharge_le hL (by omega)

/-- **The volume condition of the step below the stop** (QED3.tex 31a47c5 l.11203–11205,
l.8439–8442, `ℓ_k ≥ M v_k²`, in the form of the determinant term's hypothesis `M (-log e_k)² ≤
L M K'_k`): under the hypotheses of prop:rgfl-scales with `r ≥ 2` and `v_K ≥ 1`, at every level
`k = j + 1 < k_*`. -/
theorem natCast_pow_mul_sq_neg_log_le_of_lt_stopLevel {L m r T K : ℕ} {vK : ℝ} (hL : 13 ≤ L)
    (hvK : 1 ≤ vK) (hr : 2 ≤ r) (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (h31 : (31 * L + 16 : ℝ) < vK ^ r) (hT : depthSizeIndex L m r T vK 0 ≤ 0)
    (hK : stopDepth L m r T vK < K) {j : ℕ} (hj : j + 1 < stopLevel L m r T K vK) :
    ((L ^ m : ℕ) : ℝ) * (-Real.log (Real.exp (-depthLogCharge L vK (K - (j + 1))))) ^ 2 ≤
      ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) := by
  have hk := (stopLevel_eq (by omega) (by linarith) hscale hT hK).1
  have hs : stopDepth L m r T vK ≤ K - (j + 1) := by omega
  have hv := sq_depthLogCharge_le_unitSide hL hvK hr hscale h31 hT hs
  rw [Real.log_exp, neg_neg]
  have hM : (0 : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((L ^ m : ℕ) : ℝ) * depthLogCharge L vK (K - (j + 1)) ^ 2
      ≤ ((L ^ m : ℕ) : ℝ) * ((L : ℝ) * (L : ℝ) ^ (T + (K - (j + 1)) - m - 1)) :=
        mul_le_mul_of_nonneg_left hv hM
    _ = ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) := by
        unfold chamberFlowSide
        push_cast
        ring

/-- **The bare unit-mesh mass is at most `L^{-k}`** (QED3.tex 31a47c5 l.13335, l.13341,
l.13416: `μ_j = m̄ a_j ≤ 1`, at the unit mesh `μ̂_K = m̄ h L^{-K}`): for `m̄ > 0` and `k ≤ K`,
`μ̂_K ≤ L^{-K} ≤ 1 / L^k`. -/
theorem depthMass_le_one_div_pow_of_succ_le {L : ℕ} (hL : 1 < L) {mbar : ℝ} (hm : 0 < mbar)
    {K j : ℕ} (hj : j + 1 ≤ K) : depthMass L mbar K ≤ 1 / ((L ^ (j + 1) : ℕ) : ℝ) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL
  have hinv : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hL.le)
  calc depthMass L mbar K ≤ (L : ℝ)⁻¹ ^ K := (depthMass_bounds hL hm K).2
    _ ≤ (L : ℝ)⁻¹ ^ (j + 1) := pow_le_pow_of_le_one (inv_nonneg.2 hL0.le) hinv hj
    _ = 1 / ((L ^ (j + 1) : ℕ) : ℝ) := by rw [inv_pow, one_div, Nat.cast_pow]

/-- **The box radius below a charge ceiling** (QED3.tex 31a47c5 l.13355–13358, `p_{0,j} =
v_j^{p₀}` with `p₀` fixed before the charge; the box-radius hypothesis `p_{0,k} ≤ e_k^{-ε/4}` of
the step): for every `p₀` and `ε > 0` there is `ē > 0` such that `exp(-v) ≤ ē` gives
`v^{p₀} ≤ exp(-v)^{-ε/4}` (`v^{p₀} e^{-εv/4} → 0`). -/
theorem exists_chargeCeiling_rpow_le_exp_neg_rpow (p0 : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ v : ℝ, Real.exp (-v) ≤ ē → v ^ p0 ≤ Real.exp (-v) ^ (-ε / 4) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p0 (ε / 4) (by positivity)
  obtain ⟨V, hV⟩ := eventually_atTop.1 (ht.eventually (Iic_mem_nhds one_pos))
  refine ⟨Real.exp (-V), Real.exp_pos _, fun v hv ↦ ?_⟩
  have hVv : V ≤ v := by
    have := Real.exp_le_exp.1 hv
    linarith
  have h1 : v ^ p0 * Real.exp (-(ε / 4) * v) ≤ 1 := hV v hVv
  have hexp : Real.exp (-v) ^ (-ε / 4) = Real.exp (ε / 4 * v) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [hexp]
  calc v ^ p0 = v ^ p0 * Real.exp (-(ε / 4) * v) * Real.exp (ε / 4 * v) := by
        rw [mul_assoc, ← Real.exp_add, show -(ε / 4) * v + ε / 4 * v = 0 by ring, Real.exp_zero,
          mul_one]
    _ ≤ 1 * Real.exp (ε / 4 * v) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (ε / 4 * v) := one_mul _

/-- **Label RV124-b:** the premise `hprint` of `chamberTunedFlowPair_spec_of_printed` at κ := κ_d,
token for token, at every level k = j+1 < k_*. WEAKER: label RV124-a; for every large m only; an
existential ceiling ē chosen after (ε, m, p₀), uniform in (r, T, K, v_K, m̄), asked of the charge at
the stop — that the print's e√h ≤ ē₁ ≤ ē₀ implies e_* ≤ ē is not shown; the scale conditions of
eq:rgfl-scale-smallness are hypotheses at v_K. The fixed charge condition and the box radius are
entries of the print's ceiling inventory (l.21094, l.21119).

WEAKER than the print: at ONE decay rate `κ_d` (the rate of
`exists_chargeCeiling_chamberSingleStepActivity_windowEstimates`, carried by the existential
`∃ κd` first: the rate `κ` of `chamberTunedFlowPair_spec_of_printed` must be this `κ_d`), not at
every rate of eq:rg-contraction-polymer-parameters; its size line uses lane C9-B's
determinant theorem inside the proof (no determinant premise), on the cornered convention; the
parameter choice `c_fl L^{-3/8+6ε̄} ≤ 1/16` (l.10187–10188, l.13377) is a hypothesis, and the charge
at the stop is below an existential ceiling
(that the print's `e √h ≤ ē₁ ≤ ē₀`, l.13380, l.13415, implies `e_{k_*} ≤ ē` is not shown); the frame
is existential (label RV124-a) and the `‖·‖^x` size clause (l.13574) is not stated. READING / OPEN
for the contraction part: the print does not write the contraction on the one-connection space `K_k`
on which eq:rgfl-window-estimates is stated (l.13552–13573); it cites the pair statement
prop:rg-activity-contraction (l.10013–10039, eq:rg-contraction-window l.10032–10036, cited at
l.13579–13581), whose proof (l.10041–10203) is on the pair spaces, and the restriction sentences
(l.8673–8678, l.10037–10038, l.13544–13546), which bound only restrictions of pair activities; the
contraction on `K_k` is that proof read at one connection.

**The premise `hprint` of the tuned pair at the levels below the stop** (QED3.tex 31a47c5
eq:rgfl-window-estimates l.13552–13573 at the levels l.13672–13673 with `k = j + 1 < k_*`,
prop:rgfl-scales l.13403–13431): for one decay rate `κ_d`, every `0 < ε ≤ 1/200` with
`1 - ε < α`, every large `m` (cube side `L^m`) and every `p₀` there is a charge ceiling `ē > 0`
such that, for all `r, T, K, v_K, m̄` with the hypotheses of prop:rgfl-scales (`r ≥ 2`, the scale
condition, `v_K^r > 31 L + 16`, `𝔫_0 ≤ 0`, `s_* < K`), `v_K ≥ 1`, `m̄ > 0` (l.13335) and the
charge at the stop `e_{k_*} ≤ ē`, at every level `k = j + 1 < k_*` with level data `h` the printed
output `chamberSingleStepActivity` satisfies the premise of `norm_chamberFlowStepSucc_le_of_printed`
(the text of `hprint`, with `κ := κ_d`). The per-level hypotheses of
`exists_chargeCeiling_chamberFlowLevel_printed` are discharged: the charge (`e_k ≤ e_*`), the
volume (`natCast_pow_mul_sq_neg_log_le_of_lt_stopLevel`), the bare mass
(`depthMass_le_one_div_pow_of_succ_le`), and the fixed charge condition (l.12689–12691) and the box
radius (`exists_chargeCeiling_rpow_le_exp_neg_rpow`) as conditions on the ceiling, which the print
chooses after the constants and `p₀` (l.6250–6252, l.21146–21148); both are entries of the print's
ceiling inventory eq:constants-running-inventory (l.21094, l.21119). -/
theorem exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] :
    ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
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
  refine (exists_chargeCeiling_chamberFlowLevel_printed hρ hρ1 L hL hL8 hL2400 hα0 hα1
    (αh := 1 / 2) (by norm_num) (by norm_num) bE hbE hLfl).elim fun κd hκ ↦
      ⟨κd, hκ.1, hκ.2.1, fun ε hε hεbar hα ↦ ?_⟩
  refine (hκ.2.2 ε hε hεbar hα).elim fun CF hCF ↦ ?_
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

/-- WEAKER than the print: at ONE decay rate `κ_d` (`∃ κd` first; the rate of
`exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel`), not at every rate of
eq:rg-contraction-polymer-parameters; the size line uses lane C9-B's determinant theorem inside the
proof (no determinant premise), on the cornered convention; the parameter choice `c_fl L^{-3/8+6ε̄}
≤ 1/16` (l.13377) is a hypothesis and the charge at the stop is below an existential ceiling (that
the print's `e √h ≤ ē₁ ≤
ē₀`, l.13380, l.13415, implies `e_{k_*} ≤ ē` is not shown; the fixed charge condition and the box
radius are entries of the print's ceiling inventory, l.21094, l.21119); the frame is existential
(label RV124-a) and the `‖·‖^x` size clause (l.13574) is not stated. READING / OPEN for the
contraction part: the print does not write the contraction on the one-connection space `K_k` on
which eq:rgfl-window-estimates is stated (l.13552–13573); it cites the pair statement
prop:rg-activity-contraction (l.10013–10039, eq:rg-contraction-window l.10032–10036, cited at
l.13579–13581), whose proof (l.10041–10203) is on the pair spaces, and the restriction sentences
(l.8673–8678, l.10037–10038, l.13544–13546), which bound only restrictions of pair activities; the
contraction on `K_k` is that proof read at one connection.

**The size and Lipschitz lines of the step map below the stop** (`hΦ`, `hΦ'` of
`chamberTunedFlowPair_spec` at the levels `k = j + 1 < k_*`; QED3.tex 31a47c5
eq:rgfl-window-estimates l.13561–13571): under the hypotheses of
`exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel`, at every level `k = j + 1 < k_*`
with level data `h` the truncated map `chamberFlowStepSucc` at the rate `κ_d` has, on the unit ball,
`‖Φ_k(μ, E)‖ ≤ w'_{k+1}(‖E‖/(16 w_k^E) + 2 e_{k+1}^ε)` and the Lipschitz line with
`e_{k+1} = exp(-v̂_{K-(k+1)})`. Proof: ONE application of `norm_chamberFlowStepSucc_le_of_printed`
to `exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel` at `(j, h)`. -/
theorem exists_chargeCeiling_norm_chamberFlowStepSucc_le
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] :
    ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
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
  refine (exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel hρ hρ1 L hL hL8 hL2400 hα0
    hα1 bE hbE hLfl).elim fun κd hκ ↦ ⟨κd, hκ.1, hκ.2.1, fun ε hε hεbar hα ↦ ?_⟩
  refine (hκ.2.2 ε hε hεbar hα).mono fun m hm p0 ↦ ?_
  refine (hm p0).elim fun ē hē ↦
    ⟨ē, hē.1, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop j hj h ↦ ?_⟩
  exact norm_chamberFlowStepSucc_le_of_printed ρ L m T K vK ε α κd bE mbar p0 j h
    (hē.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop j hj h)

end Stop

end AbelianGauge
