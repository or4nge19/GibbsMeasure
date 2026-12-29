/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMap
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StepScalars
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceDimension

/-!
# The scalar data of the level-zero step

QED3.tex 31a47c5, thm:rgnl-current-step (l.12695–12742) at `k = 0`, where the incoming activity
is `𝓔 = 0` (l.12699): the step sends the mass and the vacuum of one level to
`m⁺ = L (m + m(𝓔))` and `ε^{v,+} = L³ (ε^v + ε_v(𝓔) + δε_k⁰)`; at level zero its data are
`m⁺ = L m` and `ε^{v,+} = L³ (ε^v + δε_0⁰)`, and "in particular `0 ≤ ε^{v,+} - L³ ε^v ≤ L³ q⁷`"
(l.12736–12741, `q = e_0`). The objects are those of the density identities of the step (the
`k`-forms `L (m + m(𝓔))`, `L³ (ε^v + ε_v(𝓔) + δε)` with the extractions
`chamberMassExtraction`, `chamberVacuumExtraction` at the site measure `(L^k)^{-3}/48`, complex
valued) at `k = 0`, `𝓔 = 0`, and the box energy `δε_0⁰ = sliceBoxEnergy` of the photon box of
`E_0^#` (radius `p_{0,0} = (-log e)^{p₀}`, l.6237–6238).

* `levelZeroStepScalars`: `m⁺ = L m`, `ε^{v,+} = L³ (ε^v + δε_0⁰)` and the window
  `0 ≤ ε^{v,+} - L³ ε^v ≤ L³ e⁷` under the fixed-range condition `12 e^{-p_{0,0}²/2} ≤ e⁷` of
  eq:rgnl-fixed-smallness (l.11247–11263) and `e ≤ 1`;
  `levelZeroStepScalars_of_le`: the same at the printed threshold `e ≤ e^{-15}`, `p₀ ≥ 1`;
  `levelZeroStepScalars_of_radius`: the same at a free box radius `r` (the binder of the density
  identities), the window under `r ≥ 1` and `12 e^{-r²/2} ≤ e⁷`;
  `exists_rpow_neg_log_le_rpow_neg_div_four`: the printed radius satisfies that binder's bound
  `p_{0,0} ≤ e^{-ε/4}` below a ceiling.
* `ProbabilityTheory.gaussianReal_Icc_toReal_pos_and_lt_one`,
  `LatticeGauge.Abelian.sliceBoxEnergy_pos`, `levelZeroStepScalars_window_pos`: the window is not
  the trivial one — `δε_0⁰ > 0` at every box radius `> 0`, odd `L ≥ 3` and every volume, so
  `ε^{v,+} - L³ ε^v > 0` at every charge `0 < e < 1`.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5), thm:rgnl-current-step.
* [MB1] eq:photon-Gaussian-box-mass (the box energy).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory

namespace ProbabilityTheory

/-- **The standard Gaussian mass of a symmetric interval is in `(0, 1)`** (home: Gaussian `Box`,
after `gaussianReal_Icc_toReal`): for `r > 0`, `0 < P(|g| ≤ r) < 1` — the Lebesgue measure is
absolutely continuous with respect to `gaussianReal 0 1`, and both `[-r, r]` and `(r, ∞)` have
positive length. -/
theorem gaussianReal_Icc_toReal_pos_and_lt_one {r : ℝ} (hr : 0 < r) :
    0 < (gaussianReal 0 1 (Set.Icc (-r) r)).toReal ∧
      (gaussianReal 0 1 (Set.Icc (-r) r)).toReal < 1 := by
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  have h0 : gaussianReal 0 1 (Set.Icc (-r) r) ≠ 0 := by
    intro h
    have h' := gaussianReal_absolutelyContinuous' 0 hv h
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h'
    linarith
  have hc : gaussianReal 0 1 (Set.Icc (-r) r)ᶜ ≠ 0 := by
    intro h
    have hsub : Set.Ioi r ⊆ (Set.Icc (-r) r)ᶜ := fun x hx hx' ↦ (not_le.2 hx) hx'.2
    have h' := gaussianReal_absolutelyContinuous' 0 hv (measure_mono_null hsub h)
    rw [Real.volume_Ioi] at h'
    exact ENNReal.top_ne_zero h'
  rw [prob_compl_eq_one_sub measurableSet_Icc] at hc
  have hlt : gaussianReal 0 1 (Set.Icc (-r) r) < 1 := tsub_pos_iff_lt.1 (pos_iff_ne_zero.2 hc)
  refine ⟨ENNReal.toReal_pos h0 (measure_ne_top _ _), ?_⟩
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 hlt

end ProbabilityTheory

namespace LatticeGauge.Abelian

/-- **The box energy of one block integration is positive** (home: `LineTowerDensity`, after
`sliceBoxEnergy`; [MB1, eq:photon-Gaussian-box-mass]): for odd `L ≥ 3`, every `N` and every box
radius `r > 0`, `δε⁰ = (dim V / n) (-log P(|g| ≤ r)) > 0` — `dim V = 2 (L³ - 1) N³ > 0`
(`card_sliceBasisIndex`) and `0 < P(|g| ≤ r) < 1`. -/
theorem sliceBoxEnergy_pos {L : ℕ} [NeZero L] (hL : Odd L) (hL3 : 3 ≤ L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (N : ℕ) [NeZero N] {r : ℝ}
    (hr : 0 < r) : 0 < sliceBoxEnergy (Fin 3) L κ N r := by
  obtain ⟨h0, h1⟩ := ProbabilityTheory.gaussianReal_Icc_toReal_pos_and_lt_one hr
  have hc := card_sliceBasisIndex (ι := Fin 3) (N := N) hL b
  have hL3' : 1 < L ^ 3 := Nat.one_lt_pow (by norm_num) (by omega)
  have hN : 0 < N ^ 3 := pow_pos (NeZero.pos N) 3
  have hpos : 0 < Fintype.card ((Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N) := by
    rw [hc, Fintype.card_fin]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hN
  unfold sliceBoxEnergy
  refine mul_pos (div_pos (by exact_mod_cast hpos) (by exact_mod_cast Fintype.card_pos)) ?_
  exact neg_pos.2 (Real.log_neg h0 h1)

end LatticeGauge.Abelian

namespace AbelianGauge

open Extraction LatticeGauge LatticeGauge.Abelian

/-- **The scalar data of the level-zero step** (QED3.tex 31a47c5 thm:rgnl-current-step at `k = 0`,
l.12736–12741: "`m⁺ = L m`, `ε^{v,+} = L³ (ε^v + δε_0⁰)`. In particular
`0 ≤ ε^{v,+} - L³ ε^v ≤ L³ q⁷`"), in the `k`-forms of the step's density identities at `k = 0`
and `𝓔 = 0` on any domain: `L (m + m(0)) = L m` (`chamberMassExtraction_zero`),
`L³ (ε^v + ε_v(0) + δε_0⁰) = L³ (ε^v + δε_0⁰)` (`chamberVacuumExtraction_zero`), both real, and
`L³ (ε^v + δε_0⁰) - L³ ε^v ∈ [0, L³ e⁷]`, with `δε_0⁰` the box energy at the radius
`p_{0,0} = (-log e)^{p₀}` of `E_0^#`. Hypotheses: `0 < e ≤ 1` and the fixed-range condition
`12 e^{-p_{0,0}²/2} ≤ e⁷` of eq:rgnl-fixed-smallness (l.11247–11263); then
`0 ≤ δε_0⁰ ≤ 12 e^{-p_{0,0}²/2} ≤ e⁷` (`sliceBoxEnergy_rpow_neg_log_nonneg_and_le_pow_seven`,
l.12857–12859) and `vacuumStep_zero_sub_mem_Icc`. -/
theorem levelZeroStepScalars {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (FirstLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    {D : Type*} [Zero D] (dom : Set D) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (εv m : ℝ) {e p : ℝ} (he : 0 < e)
    (he1 : e ≤ 1) (hfix : 12 * Real.exp (-((-Real.log e) ^ p) ^ 2 / 2) ≤ e ^ 7) :
    (L : ℂ) * ((m : ℂ) + chamberMassExtraction L 0 M K' (((L ^ 0 : ℕ) : ℝ)⁻¹ ^ 3 / 48)
        (0 : Finset (Fin 3 → ZMod (L * K')) → dom →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2 → ℂ))) = (((L : ℝ) * m : ℝ) : ℂ) ∧
    (L : ℂ) ^ 3 * ((εv : ℂ) + chamberVacuumExtraction L 0 M K' (((L ^ 0 : ℕ) : ℝ)⁻¹ ^ 3 / 48)
        (0 : Finset (Fin 3 → ZMod (L * K')) → dom →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2 → ℂ)) +
        (sliceBoxEnergy (Fin 3) L κb (M * K') ((-Real.log e) ^ p) : ℂ)) =
      (((L : ℝ) ^ 3 * (εv + sliceBoxEnergy (Fin 3) L κb (M * K') ((-Real.log e) ^ p)) : ℝ) : ℂ) ∧
    (L : ℝ) ^ 3 * (εv + sliceBoxEnergy (Fin 3) L κb (M * K') ((-Real.log e) ^ p)) -
        (L : ℝ) ^ 3 * εv ∈ Set.Icc 0 ((L : ℝ) ^ 3 * e ^ 7) := by
  obtain ⟨h0, h12, hfix'⟩ :=
    sliceBoxEnergy_rpow_neg_log_nonneg_and_le_pow_seven b (M * K') he he1 hfix
  refine ⟨?_, ?_, vacuumStep_zero_sub_mem_Icc (Nat.cast_nonneg L) h0 (h12.trans hfix')⟩
  · rw [chamberMassExtraction_zero, add_zero]
    push_cast
    ring
  · rw [chamberVacuumExtraction_zero, add_zero]
    push_cast
    ring

/-- **The scalar data of the level-zero step at a free box radius** (the form of the step's density
identities, whose box radius is a binder `0 < p₀ ≤ e^{-ε/4}`): at every radius `r`, the identities
`L (m + m(0)) = L m` and `L³ (ε^v + ε_v(0) + δε⁰(r)) = L³ (ε^v + δε⁰(r))`; the window
`L³ (ε^v + δε⁰(r)) - L³ ε^v ∈ [0, L³ e⁷]` when `r ≥ 1` and `12 e^{-r²/2} ≤ e⁷` (the second
condition of eq:rgnl-fixed-smallness at `p_{0,0} = r`, l.11247), from
`0 ≤ δε⁰(r) ≤ 12 e^{-r²/2}` (`sliceBoxEnergy_nonneg_and_le`). The upper bound `r ≤ e^{-ε/4}` of
the binder is not used; at the printed radius it holds below a ceiling
(`exists_rpow_neg_log_le_rpow_neg_div_four`). -/
theorem levelZeroStepScalars_of_radius {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (FirstLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    {D : Type*} [Zero D] (dom : Set D) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (εv m : ℝ) {e r : ℝ} :
    (L : ℂ) * ((m : ℂ) + chamberMassExtraction L 0 M K' (((L ^ 0 : ℕ) : ℝ)⁻¹ ^ 3 / 48)
        (0 : Finset (Fin 3 → ZMod (L * K')) → dom →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2 → ℂ))) = (((L : ℝ) * m : ℝ) : ℂ) ∧
    (L : ℂ) ^ 3 * ((εv : ℂ) + chamberVacuumExtraction L 0 M K' (((L ^ 0 : ℕ) : ℝ)⁻¹ ^ 3 / 48)
        (0 : Finset (Fin 3 → ZMod (L * K')) → dom →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2 → ℂ)) + (sliceBoxEnergy (Fin 3) L κb (M * K') r : ℂ)) =
      (((L : ℝ) ^ 3 * (εv + sliceBoxEnergy (Fin 3) L κb (M * K') r) : ℝ) : ℂ) ∧
    (1 ≤ r → 12 * Real.exp (-r ^ 2 / 2) ≤ e ^ 7 →
      (L : ℝ) ^ 3 * (εv + sliceBoxEnergy (Fin 3) L κb (M * K') r) - (L : ℝ) ^ 3 * εv ∈
        Set.Icc 0 ((L : ℝ) ^ 3 * e ^ 7)) := by
  refine ⟨?_, ?_, fun hr hfix ↦ ?_⟩
  · rw [chamberMassExtraction_zero, add_zero]
    push_cast
    ring
  · rw [chamberVacuumExtraction_zero, add_zero]
    push_cast
    ring
  · obtain ⟨h0, h12⟩ := sliceBoxEnergy_nonneg_and_le b (M * K') (by simp) hr
    exact vacuumStep_zero_sub_mem_Icc (Nat.cast_nonneg L) h0 (h12.trans hfix)

/-- **The printed box radius satisfies the binder `p₀ ≤ e^{-ε/4}` below a ceiling** (the first
condition `p_{0,k} ≤ e^{-ε/4}` of eq:rgnl-fixed-smallness, l.11247, at `p_{0,0} = (-log e)^{p₀}`,
l.6237–6238): for every exponent `p` and `ε > 0` there is `0 < ē < 1` such that
`0 < (-log e)^p ≤ e^{-ε/4}` for every `0 < e ≤ ē` (`v^p e^{-εv/4} → 0`, `v = -log e`). -/
theorem exists_rpow_neg_log_le_rpow_neg_div_four (p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ē : ℝ, 0 < ē ∧ ē < 1 ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      0 < (-Real.log e) ^ p ∧ (-Real.log e) ^ p ≤ e ^ (-ε / 4) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (ε / 4) (by positivity)
  obtain ⟨V, hV⟩ := Filter.eventually_atTop.1
    ((ht.eventually (Iic_mem_nhds one_pos)).and (Filter.eventually_ge_atTop (1 : ℝ)))
  refine ⟨Real.exp (-max V 1), Real.exp_pos _, Real.exp_lt_one_iff.2 (by
    have := le_max_right V 1
    linarith), fun e he heē ↦ ?_⟩
  have hv : max V 1 ≤ -Real.log e := by
    have h := Real.log_le_log he heē
    rw [Real.log_exp] at h
    linarith
  obtain ⟨h1, h2⟩ := hV (-Real.log e) ((le_max_left V 1).trans hv)
  have hpos : 0 < -Real.log e := lt_of_lt_of_le one_pos h2
  refine ⟨Real.rpow_pos_of_pos hpos p, ?_⟩
  have h1' : (-Real.log e) ^ p * Real.exp (-(ε / 4) * -Real.log e) ≤ 1 := h1
  have h := mul_le_mul_of_nonneg_right h1' (Real.exp_pos (ε / 4 * -Real.log e)).le
  rw [mul_assoc, ← Real.exp_add, show -(ε / 4) * -Real.log e + ε / 4 * -Real.log e = 0 by ring,
    Real.exp_zero, mul_one, one_mul] at h
  rw [Real.rpow_def_of_pos he]
  convert h using 2
  ring

/-- **The scalar data of the level-zero step at the printed threshold** (l.21136–21142: the
fixed-range condition "holds for `v ≥ 15`", `v = -log e`): `levelZeroStepScalars` for every
`p₀ ≥ 1` and `0 < e ≤ e^{-15}` (`twelve_mul_exp_neg_rpow_neg_log_sq_le_pow_seven`). -/
theorem levelZeroStepScalars_of_le {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (FirstLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    {D : Type*} [Zero D] (dom : Set D) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (εv m : ℝ) {e p : ℝ} (hp : 1 ≤ p)
    (he : 0 < e) (he15 : e ≤ Real.exp (-15)) :
    (L : ℂ) * ((m : ℂ) + chamberMassExtraction L 0 M K' (((L ^ 0 : ℕ) : ℝ)⁻¹ ^ 3 / 48)
        (0 : Finset (Fin 3 → ZMod (L * K')) → dom →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2 → ℂ))) = (((L : ℝ) * m : ℝ) : ℂ) ∧
    (L : ℂ) ^ 3 * ((εv : ℂ) + chamberVacuumExtraction L 0 M K' (((L ^ 0 : ℕ) : ℝ)⁻¹ ^ 3 / 48)
        (0 : Finset (Fin 3 → ZMod (L * K')) → dom →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2 → ℂ)) +
        (sliceBoxEnergy (Fin 3) L κb (M * K') ((-Real.log e) ^ p) : ℂ)) =
      (((L : ℝ) ^ 3 * (εv + sliceBoxEnergy (Fin 3) L κb (M * K') ((-Real.log e) ^ p)) : ℝ) : ℂ) ∧
    (L : ℝ) ^ 3 * (εv + sliceBoxEnergy (Fin 3) L κb (M * K') ((-Real.log e) ^ p)) -
        (L : ℝ) ^ 3 * εv ∈ Set.Icc 0 ((L : ℝ) ^ 3 * e ^ 7) :=
  levelZeroStepScalars dom b εv m he (he15.trans (Real.exp_le_one_iff.2 (by norm_num)))
    (twelve_mul_exp_neg_rpow_neg_log_sq_le_pow_seven hp he he15)

/-- **The level-zero vacuum window is not trivial** (witness for `levelZeroStepScalars`): for odd
`L ≥ 3`, every volume `N`, every `ε^v`, every cutoff exponent `p₀` and every charge `0 < e < 1`,
`L³ (ε^v + δε_0⁰) - L³ ε^v = L³ δε_0⁰ > 0` (`sliceBoxEnergy_pos` at the radius
`(-log e)^{p₀} > 0`). -/
theorem levelZeroStepScalars_window_pos {L : ℕ} [NeZero L] (hL : Odd L) (hL3 : 3 ≤ L)
    {κb : Type*} [Fintype κb] (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (N : ℕ)
    [NeZero N] (εv : ℝ) {e : ℝ} (p : ℝ) (he : 0 < e) (he1 : e < 1) :
    0 < (L : ℝ) ^ 3 * (εv + sliceBoxEnergy (Fin 3) L κb N ((-Real.log e) ^ p)) -
      (L : ℝ) ^ 3 * εv := by
  have hδ := sliceBoxEnergy_pos hL hL3 b N
    (Real.rpow_pos_of_pos (neg_pos.2 (Real.log_neg he he1)) p)
  have hL0 : 0 < (L : ℝ) ^ 3 := pow_pos (by exact_mod_cast NeZero.pos L) 3
  nlinarith

end AbelianGauge
