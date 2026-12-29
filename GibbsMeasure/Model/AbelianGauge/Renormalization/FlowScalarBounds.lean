/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowLevelData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepScalarBounds

/-!
# The scalar premises of the tuned flow at the level family

The three scalar premises of `chamberTunedFlowPair_spec` (QED3.tex 31a47c5 eq:rgfl-window-estimates
l.13560–13573, extraction line; eq:rg-counterterm-bounds l.8851–8855; the box energy of
thm:rgnl-current-step, l.12862–12866) discharged at every level of the flow, from lane C9's mass
bound of the step (`norm_chamberMassStep_sub_le_of_mem_chamberSingleActivitySpace`), the vacuum
extraction bound on `K_k^ℂ` and the box-energy bound at the printed threshold `e ≤ e^{-15}`:

* `abs_chamberFlowMass_sub_le_window`: `|m(E) - m(E')| ≤ c e_j^ε e_j^{3/4-8ε} ‖E - E'‖/e_j^{1/4-7ε}`
  for `c ≥ c_fl = 61 c_X K_pol` (no ball needed);
* `abs_chamberFlowVacuum_le`: `|ε_v(E)| ≤ c ‖E‖` for `c ≥ K_pol` (no ball needed);
* `abs_sliceBoxEnergy_flow_le`: `|δε_j⁰| ≤ e_j^7` for `p₀ ≥ 1` and `v_K ≥ 15`.

Odd `L` and `K'_j ≥ 13` (the scale ranges below the stop) and `κ ≥ κ₀` are the hypotheses.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer

/-- `e^ε e^{3/4-8ε} = e^{1/2} e^{1/4-7ε}` for `e > 0`: the extraction line of
eq:rgfl-window-estimates is the bound `c e^{1/2} ‖E - E'‖` written in the weights. -/
theorem rpow_mul_rpow_window {e : ℝ} (he : 0 < e) (ε : ℝ) :
    e ^ ε * e ^ (3 / 4 - 8 * ε) = e ^ (1 / 2 : ℝ) * e ^ (1 / 4 - 7 * ε) := by
  rw [← Real.rpow_add he, ← Real.rpow_add he]
  ring_nf

section Scalars

variable (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]

/-- **The extraction line of eq:rgfl-window-estimates at a level `k = j + 1 ≥ 1`** (QED3.tex
31a47c5 l.13560–13573 with eq:rg-counterterm-bounds l.8851–8855): for odd `L`, `K'_k ≥ 13`,
`κ ≥ κ₀` and `c ≥ c_fl = 61 c_X K_pol`, the extracted masses of two members of `K_k` satisfy
`|m(E) - m(E')| ≤ c e_k^ε e_k^{3/4-8ε} ‖E - E'‖ / e_k^{1/4-7ε}`. From lane C9's mass bound of the
step at `m = 0` applied to `E - E' ∈ K_k^ℂ` (the extraction is linear). GENERALISATION: every
`E, E'` of `K_k` (the print: the unit ball). -/
theorem abs_chamberFlowMass_sub_le_window (hL : Odd L) {j : ℕ}
    (hK' : 13 ≤ chamberFlowSide L m T K (j + 1)) (hκ : decay₀ ≤ κ) {c : ℝ}
    (hc : 61 * (sizeConst * count₀) ≤ c) (E E' : chamberFlowSpace L m T K vK ε α κ (j + 1)) :
    |chamberFlowMass L m T K vK ε α κ (j + 1) E - chamberFlowMass L m T K vK ε α κ (j + 1) E'| ≤
      c * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ ε *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) *
        (‖E - E'‖ / Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε)) := by
  have hf := chamberFlowSpace.fact_weight_pos L m T K vK ε j
  have he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hw : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε) :=
    Real.rpow_pos_of_pos he _
  have hn : ‖E - E'‖ = (activityNorm (fun g ↦ ((activityLegWeight
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ))
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ))
      κ (size (L * chamberFlowSide L m T K (j + 1))) Set.univ (E - E').1.1).toReal := rfl
  have key := norm_chamberMassStep_sub_le_of_mem_chamberSingleActivitySpace (θ := α)
    (R₀ := (L : ℝ) * ((L ^ m : ℕ) : ℝ)) he hL hL.pow hK' hκ (E - E').2.2 0
  rw [zero_add, mul_zero, sub_zero, norm_mul, Complex.norm_natCast, ← hn] at key
  have h1 := le_of_mul_le_mul_left key hL0
  have hsub : chamberFlowMass L m T K vK ε α κ (j + 1) E -
      chamberFlowMass L m T K vK ε α κ (j + 1) E' =
      (chamberMassExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
        (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (E - E').1.1).re := by
    rw [show (E - E').1.1 = E.1.1 - E'.1.1 from rfl, chamberMassExtraction_sub, Complex.sub_re]
    rfl
  have hfl : 61 * (sizeConst * count₀) *
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 2 : ℝ) * ‖E - E'‖ ≤
      c * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 2 : ℝ) * ‖E - E'‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg he.le _))
      (norm_nonneg _)
  have heq : c * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 2 : ℝ) * ‖E - E'‖ =
      c * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ ε *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) *
        (‖E - E'‖ / Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε)) := by
    rw [mul_assoc c (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ ε), rpow_mul_rpow_window he ε,
      mul_div_assoc', eq_div_iff hw.ne']
    ring
  rw [hsub, ← heq]
  exact (Complex.abs_re_le_norm _).trans (h1.trans hfl)

/-- **The extraction line at every level below the stop**: `chamberFlowMass` at level `0` is the
zero map of the zero space; at a level `k ≥ 1` it is `abs_chamberFlowMass_sub_le_window`. The
form of the premise `hmE` of `chamberTunedFlowPair_spec`, with `K'_k ≥ 13` below the stop. -/
theorem abs_chamberFlowMass_sub_le_window_of_lt (hL : Odd L) {t : ℕ}
    (hK' : ∀ j, 1 ≤ j → j < t → 13 ≤ chamberFlowSide L m T K j) (hκ : decay₀ ≤ κ) {c : ℝ}
    (hc : 61 * (sizeConst * count₀) ≤ c) :
    ∀ j < t, ∀ E E' : chamberFlowSpace L m T K vK ε α κ j,
      ‖E‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) →
      ‖E'‖ ≤ Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) →
      |chamberFlowMass L m T K vK ε α κ j E - chamberFlowMass L m T K vK ε α κ j E'| ≤
        c * Real.exp (-depthLogCharge L vK (K - j)) ^ ε *
          Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) *
          (‖E - E'‖ / Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε)) := by
  intro j hj E E' _ _
  cases j with
  | zero =>
    have hc0 : 0 ≤ c := le_trans (by linarith [one_le_sizeConst_mul_count₀]) hc
    simp only [chamberFlowMass, sub_self, abs_zero]
    have he := Real.exp_pos (-depthLogCharge L vK (K - 0))
    positivity
  | succ j =>
    exact abs_chamberFlowMass_sub_le_window L m T K vK ε α κ hL (hK' (j + 1) (by omega) hj) hκ hc
      E E'

omit [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))] in
/-- **The vacuum extraction bound at every level** (QED3.tex 31a47c5 eq:rg-counterterm-bounds
l.8851–8855, at the step's site measure): for odd `L`, `κ ≥ κ₀` and `c ≥ K_pol`,
`|ε_v(E)| ≤ c ‖E‖` on every level space (`K_pol M^{-3} ≤ K_pol`; level `0` is the zero space).
GENERALISATION: every `E` (the print: the unit ball). The premise `hεv` of
`chamberTunedFlowPair_spec`. -/
theorem abs_chamberFlowVacuum_le (hL : Odd L) (hκ : decay₀ ≤ κ) {c : ℝ} (hc : count₀ ≤ c) :
    ∀ j (E : chamberFlowSpace L m T K vK ε α κ j),
      |chamberFlowVacuum L m T K vK ε α κ j E| ≤ c * ‖E‖ := by
  intro j E
  have hcount : 0 ≤ count₀ := by unfold count₀; positivity
  have hc0 : 0 ≤ c := hcount.trans hc
  cases j with
  | zero =>
    simp only [chamberFlowVacuum, abs_zero]
    positivity
  | succ j =>
    have hf := chamberFlowSpace.fact_weight_pos L m T K vK ε j
    have he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
    obtain ⟨hν, hvol⟩ := chamberStepSiteMeasure_spec L (j + 1) (L ^ m)
    have hn : ‖E‖ = (activityNorm (fun g ↦ ((activityLegWeight
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ))
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ))
        κ (size (L * chamberFlowSide L m T K (j + 1))) Set.univ E.1.1).toReal := rfl
    have key := norm_chamberVacuumExtraction_le_of_mem_chamberSingleActivitySpace (θ := α)
      (R₀ := (L : ℝ) * ((L ^ m : ℕ) : ℝ)) he (hL.pow.mul hL.pow) hν hvol hκ E.2.2
    rw [← hn] at key
    have hM : (1 : ℝ) ≤ ((L ^ m : ℕ) : ℝ) ^ 3 :=
      one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero (pow_ne_zero m (NeZero.ne L))))
    have hdiv : count₀ / ((L ^ m : ℕ) : ℝ) ^ 3 ≤ c :=
      (div_le_self hcount hM).trans hc
    have hE0 : 0 ≤ ‖E‖ := norm_nonneg _
    exact (Complex.abs_re_le_norm _).trans (key.trans (mul_le_mul_of_nonneg_right hdiv hE0))

omit [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))] in
/-- **The box energy at every level** (QED3.tex 31a47c5, the proof of thm:rgnl-current-step
l.12862–12866: `0 ≤ δε_k⁰ ≤ 12 exp(-p_{0,k}²/2) ≤ e_k⁷` at the printed threshold `e_k ≤ e^{-15}`,
l.21136–21142): for `p₀ ≥ 1` and `v_K ≥ 15`, the box energy `δε_j⁰` at the box radius
`v̂_{K-j}^{p₀} = (-log e_j)^{p₀}` has `|δε_j⁰| ≤ e_j^7`. The premise `hδε` of
`chamberTunedFlowPair_spec`. -/
theorem abs_sliceBoxEnergy_flow_le {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {p0 : ℝ} (hp0 : 1 ≤ p0)
    (hvK : 15 ≤ vK) (j : ℕ) :
    |sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K j)
      (depthLogCharge L vK (K - j) ^ p0)| ≤
      Real.exp (-depthLogCharge L vK (K - j)) ^ (7 : ℝ) := by
  have he := Real.exp_pos (-depthLogCharge L vK (K - j))
  have he15 : Real.exp (-depthLogCharge L vK (K - j)) ≤ Real.exp (-15) :=
    Real.exp_le_exp.2 (neg_le_neg (hvK.trans (le_depthLogCharge (NeZero.one_le) _)))
  have hlog : -Real.log (Real.exp (-depthLogCharge L vK (K - j))) =
      depthLogCharge L vK (K - j) := by
    rw [Real.log_exp, neg_neg]
  obtain ⟨h0, h7⟩ := sliceBoxEnergy_rpow_neg_log_nonneg_and_le_pow_seven_of_le bE
    (L ^ m * chamberFlowSide L m T K j) hp0 he he15
  rw [hlog] at h0 h7
  rw [abs_of_nonneg h0, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact h7

end Scalars

end AbelianGauge
