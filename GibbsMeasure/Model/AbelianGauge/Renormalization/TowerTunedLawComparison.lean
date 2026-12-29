/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerTunedModeReading
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberRealInverses
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityBerezin
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityAllMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityCrossCheck
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityNullSet
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityReading
public import GibbsMeasure.Mathlib.Analysis.Matrix.DetComparison
public import GibbsMeasure.Mathlib.Analysis.Matrix.SchurTest
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.UnitaryTrace

/-!
# The two determinant laws at the tuned stop compared

QED3_supplement.tex 4c4750b, proof of Proposition 6.2, Step 9 (l.5343–5358): the passage from
the law `𝖯^{0,A'} ∝ det B det 𝒟` (Step 1 (i), l.5144, l.5165) to the native law `𝖯^{A'} ∝ det B`
on the box, at the terminal field `A' = A + c_θ` of the tuned stop. This file owns

* `AbelianGauge.div_le_add_three_mul_div_of_chebyshev`: the arithmetic of the last display;
* `AbelianGauge.setIntegral_div_le_add_three_mul_setIntegral_mul_div`: the comparison for a
  weighted law, with hypotheses almost everywhere and no event: from `f ≥ (9/16) d₀` where
  `δ ≤ ϰ/2`, `∫ w f ≤ 1.21 d₀ ∫ w` and `4 ϰ⁻² ∫ w δ² ≤ e ∫ w`,
  `∫_𝓑 w / ∫ w ≤ e + 3 ∫_𝓑 w f / ∫ w f`;
* `AbelianGauge.nine_sixteenths_mul_norm_det_le_norm_det_of_sum_norm_sq_le`: (K23) twice on the
  event of Step 9 (l.5352), from the mean `Y - K`, the entries of `K` and the Hilbert–Schmidt
  size of the deviation;
* `AbelianGauge.setIntegral_div_le_add_three_mul_of_coarse_mean`: Step 9 for a weighted law of
  matrices with mean `Y - K`;
* `AbelianGauge.isUnit_det_and_l2_opNorm_inv_coarseOperatorC_chamberSitePhase_le`: (K10) at the
  level-`k` chamber operator of a real field, `‖D_k(𝒜)⁻¹‖ ≤ b_k⁻¹ + μ⁻¹` (l.5328);
* `AbelianGauge.setIntegral_div_le_add_three_mul_of_chamber_mean`: Step 9 at the level-`k`
  chamber operators of `H_k (A + c)` and `H_k c`: (K10) at both, their distance in operator
  norm (l.5326–5336) and `4 ℓ³ g_- ϰ_D = 1/4` proved;
* `AbelianGauge.continuous_apply_val`: a linear functional of the even algebra along a
  continuous family is continuous;
* `AbelianGauge.setIntegral_sdiff_eq_setIntegral_indicator_mul_re`: a weight that is almost
  everywhere the real part of an integrable complex function, in its two integral forms;
* `AbelianGauge.integrableOn_det_towerBlockedOperator_mul_det`,
  `AbelianGauge.integrableOn_norm_det_towerBlockedOperator_mul_norm_det`,
  `AbelianGauge.ae_norm_det_towerBlockedOperator_mul_norm_det_eq_re`: the weight `det B det 𝒟`
  of the second law is integrable on the box and equals its modulus off the null set.

Nothing here is a claim about a mass gap.

## References

* QED3_supplement.tex 4c4750b: l.5130–5184, l.5312–5358.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory LatticeGauge LatticeGauge.Abelian AffineSignedPerm
open scoped Matrix.Norms.L2Operator

namespace AbelianGauge

/-- **The arithmetic of Step 9's last display** (QED3_supplement.tex l.5352–5358): for `I > 0`,
`d₀ > 0`, `ϰ > 0`, if `A ≤ 4 ϰ⁻² D_𝓑 + (16/(9 d₀)) J`, `D_𝓑 ≤ D`, `0 ≤ J ≤ F`, `F ≤ 1.21 d₀ I`
and `4 ϰ⁻² D ≤ e I`, then `A / I ≤ e + 3 J / F` (`(16/9) · 1.21 ≤ 3`; where `F = 0` also
`J = 0`). -/
theorem div_le_add_three_mul_div_of_chebyshev {A I F J Dl DB κ d₀ e : ℝ} (hI : 0 < I)
    (hd₀ : 0 < d₀) (hmain : A ≤ 4 / κ ^ 2 * DB + 16 / (9 * d₀) * J) (hDB : DB ≤ Dl)
    (hJ0 : 0 ≤ J) (hJF : J ≤ F) (hmean : F ≤ 1.21 * d₀ * I) (hcheb : 4 / κ ^ 2 * Dl ≤ e * I) :
    A / I ≤ e + 3 * (J / F) := by
  have h4 : (0 : ℝ) ≤ 4 / κ ^ 2 := div_nonneg (by norm_num) (sq_nonneg κ)
  have h1 : A ≤ e * I + 16 / (9 * d₀) * J := by
    have h := mul_le_mul_of_nonneg_left hDB h4
    linarith
  rw [div_le_iff₀ hI]
  rcases (hJ0.trans hJF).eq_or_lt with hF0 | hFpos
  · have hJ : J = 0 := le_antisymm (hJF.trans_eq hF0.symm) hJ0
    rw [hJ, mul_zero, add_zero] at h1
    rw [hJ, zero_div, mul_zero, add_zero]
    exact h1
  · have hk : 16 / (9 * d₀) ≤ 3 * I / F := by
      rw [div_le_div_iff₀ (mul_pos (by norm_num) hd₀) hFpos]
      nlinarith [mul_pos hd₀ hI]
    have h2 : 16 / (9 * d₀) * J ≤ 3 * I / F * J := mul_le_mul_of_nonneg_right hk hJ0
    have h3 : 3 * I / F * J = 3 * (J / F) * I := by ring
    calc A ≤ e * I + 16 / (9 * d₀) * J := h1
      _ ≤ e * I + 3 * (J / F) * I := by linarith
      _ = (e + 3 * (J / F)) * I := by ring

/-- **Step 9 of Proposition 6.2 for a weighted law, with hypotheses almost everywhere**
(QED3_supplement.tex l.5343–5358; the form of `measureReal_le_add_three_mul_setIntegral_div_of_le`
for a law that is a quotient of weighted integrals, with no event and no measurability of the
functions: that lemma is the case `w = 1` on a probability measure with its hypotheses at every
point). For a measure `ν`, a weight `w ≥ 0` with `0 < ∫ w`, `f ≥ 0` (`det 𝒟`), a function `δ`
(`‖δ𝒟‖_HS`), numbers `d₀ > 0`, `ϰ > 0`: if almost everywhere `δ ≤ ϰ/2` implies
`f ≥ (9/16) d₀`, if `∫ w f ≤ 1.21 d₀ ∫ w` and `4 ϰ⁻² ∫ w δ² ≤ e ∫ w`, then for every measurable
`𝓑`, `∫_𝓑 w / ∫ w ≤ e + 3 ∫_𝓑 w f / ∫ w f`. Proof: almost everywhere
`w ≤ 4 ϰ⁻² w δ² + (16/(9 d₀)) w f`. -/
theorem setIntegral_div_le_add_three_mul_setIntegral_mul_div {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (w f δ : Ω → ℝ) {𝓑 : Set Ω} (h𝓑 : MeasurableSet 𝓑) {d₀ κ e : ℝ}
    (hd₀ : 0 < d₀) (hκ : 0 < κ) (hw0 : ∀ x, 0 ≤ w x) (hf0 : ∀ x, 0 ≤ f x)
    (hwi : Integrable w ν) (hI : 0 < ∫ x, w x ∂ν)
    (hfi : Integrable (fun x ↦ w x * f x) ν) (hδi : Integrable (fun x ↦ w x * δ x ^ 2) ν)
    (hdet : ∀ᵐ x ∂ν, δ x ≤ κ / 2 → 9 / 16 * d₀ ≤ f x)
    (hmean : ∫ x, w x * f x ∂ν ≤ 1.21 * d₀ * ∫ x, w x ∂ν)
    (hcheb : 4 / κ ^ 2 * ∫ x, w x * δ x ^ 2 ∂ν ≤ e * ∫ x, w x ∂ν) :
    (∫ x in 𝓑, w x ∂ν) / ∫ x, w x ∂ν ≤
      e + 3 * ((∫ x in 𝓑, w x * f x ∂ν) / ∫ x, w x * f x ∂ν) := by
  have hκ2 : (0 : ℝ) < κ ^ 2 := pow_pos hκ 2
  have h9 : (0 : ℝ) < 9 * d₀ := mul_pos (by norm_num) hd₀
  have hpt : ∀ᵐ x ∂ν, w x ≤ 4 / κ ^ 2 * (w x * δ x ^ 2) + 16 / (9 * d₀) * (w x * f x) := by
    filter_upwards [hdet] with x hx
    have hw := hw0 x
    by_cases h : δ x ≤ κ / 2
    · have hfx := hx h
      have h1 : 1 ≤ 16 / (9 * d₀) * f x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h9]
        linarith
      have h2 : 0 ≤ 4 / κ ^ 2 * (w x * δ x ^ 2) :=
        mul_nonneg (div_nonneg (by norm_num) hκ2.le) (mul_nonneg hw (sq_nonneg _))
      have h3 : w x * 1 ≤ w x * (16 / (9 * d₀) * f x) := mul_le_mul_of_nonneg_left h1 hw
      have h4 : w x * (16 / (9 * d₀) * f x) = 16 / (9 * d₀) * (w x * f x) := by ring
      linarith
    · have hlt : κ / 2 < δ x := lt_of_not_ge h
      have hsq : κ ^ 2 / 4 ≤ δ x ^ 2 := by
        nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hlt), mul_pos (sub_pos.2 hlt) hκ]
      have h1 : 1 ≤ 4 / κ ^ 2 * δ x ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hκ2]
        linarith
      have h2 : 0 ≤ 16 / (9 * d₀) * (w x * f x) :=
        mul_nonneg (div_nonneg (by norm_num) h9.le) (mul_nonneg hw (hf0 x))
      have h3 : w x * 1 ≤ w x * (4 / κ ^ 2 * δ x ^ 2) := mul_le_mul_of_nonneg_left h1 hw
      have h4 : w x * (4 / κ ^ 2 * δ x ^ 2) = 4 / κ ^ 2 * (w x * δ x ^ 2) := by ring
      linarith
  have hi1 : Integrable (fun x ↦ 4 / κ ^ 2 * (w x * δ x ^ 2)) ν := hδi.const_mul _
  have hi2 : Integrable (fun x ↦ 16 / (9 * d₀) * (w x * f x)) ν := hfi.const_mul _
  have e1 : ∫ x in 𝓑, (4 / κ ^ 2 * (w x * δ x ^ 2) + 16 / (9 * d₀) * (w x * f x)) ∂ν =
      4 / κ ^ 2 * ∫ x in 𝓑, w x * δ x ^ 2 ∂ν + 16 / (9 * d₀) * ∫ x in 𝓑, w x * f x ∂ν :=
    (integral_add hi1.integrableOn hi2.integrableOn).trans
      (congrArg₂ (· + ·) (integral_const_mul _ _) (integral_const_mul _ _))
  have hmain : ∫ x in 𝓑, w x ∂ν ≤
      4 / κ ^ 2 * ∫ x in 𝓑, w x * δ x ^ 2 ∂ν + 16 / (9 * d₀) * ∫ x in 𝓑, w x * f x ∂ν := by
    rw [← e1]
    exact integral_mono_ae hwi.integrableOn (hi1.integrableOn.add hi2.integrableOn)
      (ae_restrict_of_ae hpt)
  exact div_le_add_three_mul_div_of_chebyshev hI hd₀ hmain
    (setIntegral_le_integral hδi (ae_of_all _ fun x ↦ mul_nonneg (hw0 x) (sq_nonneg _)))
    (setIntegral_nonneg h𝓑 fun x _ ↦ mul_nonneg (hw0 x) (hf0 x))
    (setIntegral_le_integral hfi (ae_of_all _ fun x ↦ mul_nonneg (hw0 x) (hf0 x))) hmean hcheb

/-- **(K23) twice on the event of Step 9** (QED3_supplement.tex l.5352: "On the event
`{‖𝒟 - D_{k⋆}(𝒜')‖ ≤ ϰ_D}`, two applications of (K23), together with
`g_⋆ ϰ_D ≤ g_- ϰ_D = (16 ℓ_⋆³)⁻¹`, give `det 𝒟 ≥ (9/16) det D_{k⋆}(c_θ)`"): for square complex
matrices with `Y`, `Z` invertible, `‖Y⁻¹‖ ≤ g`, `‖Z⁻¹‖ ≤ g`, `‖Y - Z‖ ≤ ϰ` in the `L²` operator
norm, a matrix `K` whose entries have moduli of sum at most `ϰ/2` (`K_E`, l.5179, l.5353) and
`X` with `∑ |(X - (Y - K))_{ab}|² ≤ (ϰ/2)²` (the Hilbert–Schmidt size of `δ𝒟`, the mean being
`Y - K`), if `d g ϰ ≤ 1/4`, `d` the size, then `(9/16) |det Z| ≤ |det X|`. -/
theorem nine_sixteenths_mul_norm_det_le_norm_det_of_sum_norm_sq_le {n : Type*} [Fintype n]
    [DecidableEq n] {X Y Z K : Matrix n n ℂ} {g κ : ℝ} (hκ : 0 ≤ κ) (hY : IsUnit Y.det)
    (hZ : IsUnit Z.det) (hYg : ‖Y⁻¹‖ ≤ g) (hZg : ‖Z⁻¹‖ ≤ g)
    (hX : ∑ a, ∑ b, ‖(X - (Y - K)) a b‖ ^ 2 ≤ (κ / 2) ^ 2)
    (hK : ∑ a, ∑ b, ‖K a b‖ ≤ κ / 2) (hYZ : ‖Y - Z‖ ≤ κ)
    (hd : Fintype.card n * (g * κ) ≤ 1 / 4) :
    9 / 16 * ‖Z.det‖ ≤ ‖X.det‖ := by
  have hg : 0 ≤ g := (norm_nonneg _).trans hYg
  have hκ2 : 0 ≤ κ / 2 := div_nonneg hκ zero_le_two
  have h1 : ‖X - (Y - K)‖ ≤ κ / 2 := by
    have hF := (Matrix.l2_opNorm_sq_le_re_trace_conjTranspose_mul_self (X - (Y - K))).trans_eq
      ((Matrix.re_trace_conjTranspose_mul_self (X - (Y - K))).trans Finset.sum_comm)
    exact (sq_le_sq₀ (norm_nonneg _) hκ2).1 (hF.trans hX)
  have hT0 : 0 ≤ ∑ a, ∑ b, ‖K a b‖ :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ norm_nonneg _
  have h2 : ‖K‖ ≤ κ / 2 := by
    have h := Matrix.l2_opNorm_le_sqrt_mul_of_row_col_sum_le (A := K) hT0 hT0
      (fun i ↦ Finset.single_le_sum (f := fun a ↦ ∑ b, ‖K a b‖)
        (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ norm_nonneg _) (Finset.mem_univ i))
      (fun j ↦ Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (f := fun b ↦ ‖K i b‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j))
    rw [Real.sqrt_mul_self hT0] at h
    exact h.trans hK
  have hXY : ‖X - Y‖ ≤ κ := by
    have e : X - Y = (X - (Y - K)) - K := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  have hd1 : (Fintype.card n : ℝ) * (g * κ) ≤ 1 := hd.trans (by norm_num)
  have h := Matrix.sq_one_sub_card_mul_mul_norm_det_le_norm_det hY hZ hYg hZg hXY hYZ hd1
  have h7 : (0 : ℝ) ≤ 7 / 4 - (Fintype.card n : ℝ) * (g * κ) := by linarith
  have h916 : (9 : ℝ) / 16 ≤ (1 - (Fintype.card n : ℝ) * (g * κ)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hd) h7]
  exact (mul_le_mul_of_nonneg_right h916 (norm_nonneg _)).trans h

/-- **Step 9 of Proposition 6.2 for a weighted law of matrices with the mean `Y - K`**
(QED3_supplement.tex l.5343–5358, with Step 1 (ii), l.5175–5180): on a measurable set `S`, for a
weight `w ≥ 0` with `I = ∫_S w > 0`, matrices `𝒟(z)`, invertible `Y` (`D_{k⋆}(𝒜')`) and `Z`
(`D_{k⋆}(c_θ)`) with inverses of `L²` operator norm at most `g`, `‖Y - Z‖ ≤ ϰ`, `d g ϰ ≤ 1/4`,
a matrix `K` (`K_E`) whose entries have moduli of sum at most `ϰ/2`, the Hilbert–Schmidt
variance `∫_S w ∑ |(𝒟 - (Y - K))_{ab}|² ≤ I C₂` with `4 ϰ⁻² C₂ ≤ e`, and the mean
`∫_S w |det 𝒟| ≤ 1.21 |det Z| I`: for every measurable `𝓑`,
`∫_{𝓑 ∩ S} w / I ≤ e + 3 ∫_{𝓑 ∩ S} w |det 𝒟| / ∫_S w |det 𝒟|`. -/
theorem setIntegral_div_le_add_three_mul_of_coarse_mean {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {ν : Measure Ω} {S : Set Ω} {w : Ω → ℝ}
    {𝒟 : Ω → Matrix ι ι ℂ} {Y Z K : Matrix ι ι ℂ} {I g κ e C₂ : ℝ} (hw0 : ∀ z, 0 ≤ w z)
    (hwi : IntegrableOn w S ν) (hI : I = ∫ z in S, w z ∂ν) (hIpos : 0 < I)
    (hfi : IntegrableOn (fun z ↦ w z * ‖(𝒟 z).det‖) S ν)
    (hvarI : IntegrableOn (fun z ↦ w z * ∑ a, ∑ b, ‖(𝒟 z - (Y - K)) a b‖ ^ 2) S ν)
    (hvar : ∫ z in S, w z * ∑ a, ∑ b, ‖(𝒟 z - (Y - K)) a b‖ ^ 2 ∂ν ≤ I * C₂) (hκ : 0 < κ)
    (hK : ∑ a, ∑ b, ‖K a b‖ ≤ κ / 2) (hY : IsUnit Y.det) (hZ : IsUnit Z.det)
    (hYg : ‖Y⁻¹‖ ≤ g) (hZg : ‖Z⁻¹‖ ≤ g) (hYZ : ‖Y - Z‖ ≤ κ)
    (hd : Fintype.card ι * (g * κ) ≤ 1 / 4) (hcheb : 4 / κ ^ 2 * C₂ ≤ e)
    (hmean : ∫ z in S, w z * ‖(𝒟 z).det‖ ∂ν ≤ 1.21 * ‖Z.det‖ * I) {𝓑 : Set Ω}
    (h𝓑 : MeasurableSet 𝓑) :
    (∫ z in 𝓑 ∩ S, w z ∂ν) / I ≤
      e + 3 * ((∫ z in 𝓑 ∩ S, w z * ‖(𝒟 z).det‖ ∂ν) / ∫ z in S, w z * ‖(𝒟 z).det‖ ∂ν) := by
  have hd₀ : 0 < ‖Z.det‖ := norm_pos_iff.2 hZ.ne_zero
  have hsum0 : ∀ z, 0 ≤ ∑ a, ∑ b, ‖(𝒟 z - (Y - K)) a b‖ ^ 2 := fun z ↦
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _
  have hsq : ∀ z, √(∑ a, ∑ b, ‖(𝒟 z - (Y - K)) a b‖ ^ 2) ^ 2 =
      ∑ a, ∑ b, ‖(𝒟 z - (Y - K)) a b‖ ^ 2 := fun z ↦ Real.sq_sqrt (hsum0 z)
  have hδi : Integrable (fun z ↦ w z * √(∑ a, ∑ b, ‖(𝒟 z - (Y - K)) a b‖ ^ 2) ^ 2)
      (ν.restrict S) := by
    simp only [hsq]
    exact hvarI
  have hdet : ∀ᵐ z ∂ν.restrict S, √(∑ a, ∑ b, ‖(𝒟 z - (Y - K)) a b‖ ^ 2) ≤ κ / 2 →
      9 / 16 * ‖Z.det‖ ≤ ‖(𝒟 z).det‖ := ae_of_all _ fun z hz ↦
    nine_sixteenths_mul_norm_det_le_norm_det_of_sum_norm_sq_le hκ.le hY hZ hYg hZg
      ((hsq z).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2)) hK hYZ hd
  have hIe : ∫ z, w z ∂ν.restrict S = I := hI.symm
  have hm : ∫ z, w z * ‖(𝒟 z).det‖ ∂ν.restrict S ≤ 1.21 * ‖Z.det‖ * ∫ z, w z ∂ν.restrict S := by
    rw [hIe]
    exact hmean
  have hch : 4 / κ ^ 2 * ∫ z, w z * √(∑ a, ∑ b, ‖(𝒟 z - (Y - K)) a b‖ ^ 2) ^ 2 ∂ν.restrict S ≤
      e * ∫ z, w z ∂ν.restrict S := by
    rw [hIe]
    simp only [hsq]
    calc 4 / κ ^ 2 * ∫ z in S, w z * ∑ a, ∑ b, ‖(𝒟 z - (Y - K)) a b‖ ^ 2 ∂ν
        ≤ 4 / κ ^ 2 * (I * C₂) :=
          mul_le_mul_of_nonneg_left hvar (div_nonneg (by norm_num) (sq_nonneg κ))
      _ = 4 / κ ^ 2 * C₂ * I := by ring
      _ ≤ e * I := mul_le_mul_of_nonneg_right hcheb hIpos.le
  have hA := setIntegral_div_le_add_three_mul_setIntegral_mul_div (ν.restrict S) w
    (fun z ↦ ‖(𝒟 z).det‖) (fun z ↦ √(∑ a, ∑ b, ‖(𝒟 z - (Y - K)) a b‖ ^ 2)) h𝓑 hd₀ hκ hw0
    (fun z ↦ norm_nonneg _) hwi (hIpos.trans_eq hIe.symm) hfi hδi hdet hm hch
  rw [Measure.restrict_restrict h𝓑, hIe] at hA
  exact hA

/-- **A weight that is almost everywhere the real part of an integrable complex function**: for
`F` integrable on `S` and `W = Re F` almost everywhere on `S`, and a measurable `𝓖`,
`∫_{S ∖ 𝓖} W = ∫_S 1_{𝓖ᶜ} Re F` and `∫_S W = Re ∫_S F` (the two forms of a law proportional to
a nonnegative complex weight: with the modulus, and with the real part under an indicator). -/
theorem setIntegral_sdiff_eq_setIntegral_indicator_mul_re {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {S 𝓖 : Set Ω} (h𝓖 : MeasurableSet 𝓖) {W : Ω → ℝ} {F : Ω → ℂ}
    (hF : IntegrableOn F S ν) (hW : ∀ᵐ z ∂ν.restrict S, W z = (F z).re) :
    (∫ z in S \ 𝓖, W z ∂ν =
        ∫ z in S, (𝓖ᶜ).indicator (fun _ ↦ (1 : ℝ)) z * (F z).re ∂ν) ∧
      ∫ z in S, W z ∂ν = (∫ z in S, F z ∂ν).re := by
  refine ⟨?_, (integral_congr_ae hW).trans (integral_re hF)⟩
  rw [Set.sdiff_eq_compl_inter, Set.inter_comm, ← setIntegral_indicator h𝓖.compl]
  refine integral_congr_ae ?_
  filter_upwards [hW] with z hz
  by_cases h : z ∈ 𝓖ᶜ
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    exact hz.trans (one_mul _).symm
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    exact (zero_mul _).symm

section Chamber

open Extraction

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **(K10) at the level-`j` chamber operator of a real field** (QED3_supplement.tex l.5328:
"`‖D_k(𝒜)⁻¹‖ ≤ g_k := b_k⁻¹ + μ_k⁻¹` by (K10)"; QED3.tex 31a47c5 l.14979–14980): for a Hermitian
spin family, nonnegative balanced weights, `ρ ≥ 0`, `L > 1`, `j ≥ 1`, a torus `T = L^j N'`,
`μ > 0`, every charge and every REAL link field `B`, the coarse operator `D_j(B)` of the
level-`j` data (mesh `L^{-j}`, penalty `b_j`, the blocks `torusBlockIndex (L^j) N'`, the phases
`chamberSitePhase L j q B`) is invertible and `‖D_j(B)⁻¹‖ ≤ b_j⁻¹ + μ⁻¹` in the `L²` operator
norm: `norm_inv_coarseOperatorC_le_inv_add_inv_of_circle` at the `U(1)` phases of `B`, as
`isUnit_det_chamberOperators_of_im_eq_zero`. -/
theorem isUnit_det_and_l2_opNorm_inv_coarseOperatorC_chamberSitePhase_le
    {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian) {w : Fin 4 → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (L : ℕ) [NeZero L] (hL : 1 < L) (j : ℕ) (hj : 1 ≤ j) {T N' : ℕ} [NeZero T] [NeZero N']
    (hT : T = L ^ j * N') {μ : ℝ} (hμ : 0 < μ) (q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (hB : ∀ l, (B l).im = 0) :
    IsUnit (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ j) N' (siteCast hT x)) ((L ^ j : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L j) μ (linkPhaseC q B) (chamberSitePhase L j q B)).det ∧
      ‖(coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ j) N' (siteCast hT x)) ((L ^ j : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L j) μ (linkPhaseC q B) (chamberSitePhase L j q B))⁻¹‖ ≤
        (blockPenaltyCoeff (L : ℝ) j)⁻¹ + μ⁻¹ := by
  have hψ := norm_chamberSitePhase_of_im_eq_zero L j q hB
  obtain ⟨r, rfl⟩ := exists_eq_ofReal_of_im_eq_zero hB
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) j :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) (sub_le_blockPenaltyCoeff hL1 hj)
  have hη : (0 : ℝ) < ((L ^ j : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j))
  have hN0 : (L ^ j) ^ 3 ≠ 0 := pow_ne_zero 3 (pow_ne_zero j (NeZero.ne L))
  have H := isUnit_det_fineOperatorC_blockedOperatorC_coarseOperatorC_of_circle
    (ZMod.torusCast T) hγ hw0 hwb hρ (fun x ↦ torusBlockIndex (L ^ j) N' (siteCast hT x)) hη hb hμ
    hN0 (card_filter_torusBlockIndex_siteCast (L ^ j) hT)
    (fun b ↦ Circle.exp (q * r (LatticeLink.equivCubicalCell.symm b))) _ hψ
  have K := norm_inv_coarseOperatorC_le_inv_add_inv_of_circle (ZMod.torusCast T) γ w ρ
    (fun x ↦ torusBlockIndex (L ^ j) N' (siteCast hT x)) ((L ^ j : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff (L : ℝ) j) μ hγ hρ hw0 hwb hη hb hμ hN0
    (card_filter_torusBlockIndex_siteCast (L ^ j) hT)
    (fun b ↦ Circle.exp (q * r (LatticeLink.equivCubicalCell.symm b)))
    (chamberSitePhase L j q fun l ↦ (r l : ℂ)) hψ H.2.1
  rw [← linkPhaseC_ofReal_eq_circle q r] at K
  exact K

end Chamber

open Extraction in
/-- **Step 9 of Proposition 6.2 at the level-`k` chamber operators** (QED3_supplement.tex 4c4750b
l.5343–5358 with Step 8, l.5326–5336): `setIntegral_div_le_add_three_mul_of_coarse_mean` at
`Y = D_k(H_k (A + c))`, `Z = D_k(H_k c)` (`𝒜' = H_k A'`, `A' = A + c_θ`, and `c_θ`), with
`g = g_- = b_-⁻¹ + μ⁻¹`, `b_- = 1 - L⁻¹`, and `ϰ = ϰ_D = (16 ℓ³ g_-)⁻¹` (l.5133–5134). For odd
`L > 1`, `k ≥ 1`, `0 ≤ ρ ≤ 1`, `0 < μ ≤ 1`, `0 < e ≤ 1`, a coclosed `A` of mean zero with
`|dA|_∞ ≤ r_1`, the kernel bound `L^k |H_k B| ≤ C_0 |B|_∞` (l.5329), the first clause of the
terminal smallness (l.8277–8278) and `12 r_1 ≤ μ² ϰ_D`: PROVED here are (K10) at both fields,
`‖Y - Z‖ ≤ 12 μ⁻² e C_0 ℓ^{5/2} r_1 ≤ ϰ_D` (the vector form
`sum_norm_coarseOperatorC_chamberPhotonField_add_dirConst_sub_mulVec_sq_le` read as an operator
norm) and `4 ℓ³ g_- ϰ_D = 1/4`. The hypotheses on the law are those of
`setIntegral_div_le_add_three_mul_of_coarse_mean`. This is the print's two-operator
form (reference `c_θ`, l.5348–5352); no statement of this library applies it: at the
tuned stop the case `Z = Y` is used
(`setIntegral_div_le_add_three_mul_of_chamber_mean_self`). -/
theorem setIntegral_div_le_add_three_mul_of_chamber_mean {L : ℕ} [NeZero L] (hL : Odd L)
    (hL1 : 1 < L) (k N : ℕ) [NeZero N] (hk : 1 ≤ k) {ρ μ e C₀ r₁ ε : ℝ} (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (hε : ε ≤ 4)
    (hC₀ : ∀ (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (β : ℝ), (∀ c, |B c| ≤ β) →
      ∀ l, (L : ℝ) ^ k * |lineLandauMinimizer L N k B l| ≤ C₀ * β)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hdiv : LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0)
    (hmean0 : ∀ i, ∑ z, A ⟨z, i⟩ = 0)
    (hcurl : ∀ Q, |LatticeGauge.Abelian.curl (Pi.single · 1) A Q| ≤ r₁)
    (c : Fin 3 → ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {S : Set Ω} {w : Ω → ℝ}
    {𝒟 : Ω → Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))
      ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ}
    {K : Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ}
    {I E C₂ : ℝ} :
    let g := (1 - (L : ℝ)⁻¹)⁻¹ + μ⁻¹
    let κD := (16 * (N : ℝ) ^ 3 * g)⁻¹
    let Y := coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC e (chamberPhotonField L k N rfl (A + fun m ↦ c m.dir) + 0 +
          chamberSeamField (L ^ k * N) αχ))
        (chamberSitePhase L k e (chamberPhotonField L k N rfl (A + fun m ↦ c m.dir) + 0 +
          chamberSeamField (L ^ k * N) αχ))
    let Z := coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC e (chamberPhotonField L k N rfl (fun m ↦ c m.dir) + 0 +
          chamberSeamField (L ^ k * N) αχ))
        (chamberSitePhase L k e (chamberPhotonField L k N rfl (fun m ↦ c m.dir) + 0 +
          chamberSeamField (L ^ k * N) αχ))
    8 * C₀ ^ 2 * (N : ℝ) ^ 6 * g ≤ e ^ (-ε / 2) → 12 * r₁ ≤ μ ^ 2 * κD →
    (∀ z, 0 ≤ w z) → IntegrableOn w S ν → I = ∫ z in S, w z ∂ν → 0 < I →
    IntegrableOn (fun z ↦ w z * ‖(𝒟 z).det‖) S ν →
    IntegrableOn (fun z ↦ w z * ∑ a, ∑ b, ‖(𝒟 z - (Y - K)) a b‖ ^ 2) S ν →
    ∫ z in S, w z * ∑ a, ∑ b, ‖(𝒟 z - (Y - K)) a b‖ ^ 2 ∂ν ≤ I * C₂ →
    ∑ a, ∑ b, ‖K a b‖ ≤ κD / 2 → 4 / κD ^ 2 * C₂ ≤ E →
    ∫ z in S, w z * ‖(𝒟 z).det‖ ∂ν ≤ 1.21 * ‖Z.det‖ * I →
    ∀ 𝓑 : Set Ω, MeasurableSet 𝓑 →
      (∫ z in 𝓑 ∩ S, w z ∂ν) / I ≤
        E + 3 * ((∫ z in 𝓑 ∩ S, w z * ‖(𝒟 z).det‖ ∂ν) / ∫ z in S, w z * ‖(𝒟 z).det‖ ∂ν) := by
  intro g κD Y Z hsmall hr₁c hw0 hwi hI hIpos hfi hvarI hvar hK hcheb hmean 𝓑 h𝓑
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1r : (1 : ℝ) < L := by exact_mod_cast hL1
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 NeZero.one_le
  have hNpos : (0 : ℝ) < N := by linarith
  have hbm0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1r)
  have hbm1 : 1 - (L : ℝ)⁻¹ ≤ 1 := sub_le_self _ (inv_nonneg.2 hL0.le)
  have hb0 : 1 - (L : ℝ)⁻¹ ≤ blockPenaltyCoeff (L : ℝ) k := sub_le_blockPenaltyCoeff hL1r hk
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1r hk
  have hbpos : 0 < blockPenaltyCoeff (L : ℝ) k := hbm0.trans_le hb0
  have hgpos : 0 < g := add_pos (inv_pos.2 hbm0) (inv_pos.2 hμ)
  have hκD : 0 < κD := inv_pos.2 (mul_pos (mul_pos (by norm_num) (pow_pos hNpos 3)) hgpos)
  have hsup := (coclosed_mem_terminalSmall_and_abs_le hdiv hmean0 hcurl).2.2
  -- (K10) at both fields
  have him : ∀ (X : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
      (l : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3)),
      ((chamberPhotonField L k N rfl X + 0 + chamberSeamField (L ^ k * N) αχ) l).im = 0 :=
    fun X l ↦ by
      rw [chamberPhotonField_add_zero_add_chamberSeamField_eq_ofReal]
      exact Complex.ofReal_im _
  have hY := isUnit_det_and_l2_opNorm_inv_coarseOperatorC_chamberSitePhase_le
    isHermitian_chamberGamma (fun i ↦ by fin_cases i <;> simp) sum_smul_bondDirection_standard
    hρ L hL1 k hk (T := L ^ k * N) (N' := N) rfl hμ e _ (him (A + fun m ↦ c m.dir))
  have hZ := isUnit_det_and_l2_opNorm_inv_coarseOperatorC_chamberSitePhase_le
    isHermitian_chamberGamma (fun i ↦ by fin_cases i <;> simp) sum_smul_bondDirection_standard
    hρ L hL1 k hk (T := L ^ k * N) (N' := N) rfl hμ e _
    (him fun m : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ c m.dir)
  have hg : (blockPenaltyCoeff (L : ℝ) k)⁻¹ + μ⁻¹ ≤ g :=
    add_le_add (inv_anti₀ hbm0 hb0) le_rfl
  -- `e C_0 ℓ^{5/2} r_1 ≤ r_1`
  have hck : 0 < towerCurlScale L (Fin 3) k := towerCurlScale_pos k
  have hqc : |e / towerCurlScale L (Fin 3) k| * towerCurlScale L (Fin 3) k = e := by
    rw [abs_div, abs_of_pos he, abs_of_pos hck, div_mul_cancel₀ _ hck.ne']
  have hdiv' : LatticeGauge.Abelian.divergence (Pi.single · 1)
      (towerCurlScale L (Fin 3) k • A) = 0 := by
    rw [map_smul, hdiv, smul_zero]
  have hmean'' : ∀ i, ∑ z, (towerCurlScale L (Fin 3) k • A) ⟨z, i⟩ = 0 := fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hmean0 i, mul_zero]
  have hcurl' : ∀ Q, |LatticeGauge.Abelian.curl (Pi.single · 1)
      (towerCurlScale L (Fin 3) k • A) Q| ≤ towerCurlScale L (Fin 3) k * r₁ := fun Q ↦ by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hck]
    exact mul_le_mul_of_nonneg_left (hcurl Q) hck.le
  have hsm := (abs_mul_lineLandauMinimizer_le_of_terminalSmallness L k N hC₀
    (towerCurlScale L (Fin 3) k • A) hdiv' hmean'' (q := e / towerCurlScale L (Fin 3) k)
    (r₁ := r₁) hcurl' hbm0 hbm1 hμ.le hε (by rw [hqc]; exact he1)
    (by rw [hqc]; exact hsmall)).2
  rw [hqc] at hsm
  -- the distance `‖Y - Z‖ ≤ ϰ_D`
  have hc0 : ∀ i, |c i - c i| ≤ (0 : ℝ) := fun i ↦ by simp
  have ha0 := (mul_nonneg (pow_nonneg hL0.le k) (abs_nonneg _)).trans
    (mul_abs_linkTransport_lineLandauMinimizer_add_dirConst_sub_le k N hC₀ A hsup c c hc0
      ⟨0, 0⟩)
  have hbound : 12 * μ⁻¹ ^ 2 * (e * (C₀ * ((N : ℝ) ^ (5 / 2 : ℝ) * r₁) + 0)) ≤ κD := by
    rw [add_zero]
    calc 12 * μ⁻¹ ^ 2 * (e * (C₀ * ((N : ℝ) ^ (5 / 2 : ℝ) * r₁)))
        = μ⁻¹ ^ 2 * (12 * (e * C₀ * (N : ℝ) ^ (5 / 2 : ℝ) * r₁)) := by ring
      _ ≤ μ⁻¹ ^ 2 * (12 * r₁) :=
          mul_le_mul_of_nonneg_left (by linarith only [hsm]) (sq_nonneg _)
      _ ≤ μ⁻¹ ^ 2 * (μ ^ 2 * κD) := mul_le_mul_of_nonneg_left hr₁c (sq_nonneg _)
      _ = κD := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hμ.ne', one_pow, one_mul]
  have hx0 : 0 ≤ 12 * μ⁻¹ ^ 2 * (e * (C₀ * ((N : ℝ) ^ (5 / 2 : ℝ) * r₁) + 0)) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg he.le ha0)
  have hvec := sum_norm_coarseOperatorC_chamberPhotonField_add_dirConst_sub_mulVec_sq_le hL k N
    hρ hρ1 hbpos.le hb1 hμ hμ1 he.le hC₀ A hsup c c hc0 αχ
  have hYZ := Matrix.l2_opNorm_le_of_sum_norm_mulVec_sq_le hκD.le
    fun v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ ↦ (hvec v).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hbound 2)
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
  -- the count `4 ℓ³` and `4 ℓ³ g_- ϰ_D = 1/4`
  have hcard : (Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) : ℝ) = 4 * (N : ℝ) ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_sum,
      Fintype.card_fin]
    push_cast
    ring
  have h4 : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 → 4 * x * (y * (16 * x * y)⁻¹) = 1 / 4 :=
    fun {x y} hx hy ↦ by
      have h : 4 * x * (y * (16 * x * y)⁻¹) = 4 * 16⁻¹ * (x * x⁻¹) * (y * y⁻¹) := by
        rw [mul_inv, mul_inv]
        ring
      rw [h, mul_inv_cancel₀ hx, mul_inv_cancel₀ hy]
      norm_num
  have hd : (Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) : ℝ) * (g * κD) ≤ 1 / 4 := by
    rw [hcard]
    exact le_of_eq (h4 (pow_pos hNpos 3).ne' hgpos.ne')
  exact setIntegral_div_le_add_three_mul_of_coarse_mean (Y := Y) (Z := Z) (g := g) (κ := κD)
    hw0 hwi hI hIpos hfi hvarI hvar hκD hK hY.1 hZ.1 (hY.2.trans hg) (hZ.2.trans hg) hYZ hd
    hcheb hmean h𝓑

section Stop

open Filter Topology ProbabilityTheory ExteriorAlgebra EuclideanSpace
open scoped ComplexOrder
open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph
  ExteriorAlgebra.WeightedEven

/-- **A linear functional of the even algebra is continuous along a continuous family** (the
continuity companion of `apply_val_integral`). -/
theorem continuous_apply_val {X : Type*} [TopologicalSpace X] {κ : Type*} [Fintype κ]
    [LinearOrder κ] (ℓ : ExteriorAlgebra ℂ ((κ ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ℂ)
    {f : X → WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) 1} (hf : Continuous f) :
    Continuous fun x ↦ ℓ (WeightedEven.val _ 1 (f x)) :=
  (LinearMap.toContinuousLinearMap (ℓ.comp (WeightedEven.val _ 1).toLinearMap)).continuous.comp
    hf

/-- **`det B · det 𝒟` is integrable on the box** (QED3_supplement.tex 4c4750b l.5144,
l.5162–5166: `𝖯^{0,A'} ∝ det 𝒟_0 mup`, and `det 𝒟_0` is a constant times `det B det 𝒟`): for
`L > 1` and `ρ ≥ 0`, at every reference mass, real added mass, depth, radii and terminal field at
which `det B` does not vanish identically in the box coordinates, `det B det 𝒟` is integrable on
the box for the standard Gaussian of the coordinates: off the null set `{det B = 0}` it is the
Berezin integral of the joint density (`berezin_val_towerJointDensity`,
`det_towerBlockedOperator_mul_det_towerCoarseOperator`), which is continuous in the coordinates
(`continuous_towerJointDensity_towerFluctOfBasis`, `continuous_apply_val`). -/
theorem integrableOn_det_towerBlockedOperator_mul_det (L : ℕ) [NeZero L]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (hL : 1 < L) (hρ : 0 ≤ ρ) (m : ℝ)
    (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    {z₀ : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ}
    (h0 : (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
      (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z₀ ⟨i, l⟩)).det ≠ 0) :
    IntegrableOn (fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦
      (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
          (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det *
        (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
          (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det)
      (towerBox (Fin 3) L (κ := κb) (j + 1) N qb)
      (Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N (j + 1) ↦ gaussianReal 0 1) := by
  have hae := ae_isUnit_det_towerBlockedOperator_towerFluctOfBasis L chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1) N q αχ (μ + m) A qb (z₀ := z₀) h0
  have hsK : IsCompact (towerBox (Fin 3) L (κ := κb) (j + 1) N qb) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hΦc := continuous_apply_val (berezin (Pi.basisFun ℂ
    (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)))
    (continuous_towerJointDensity_towerFluctOfBasis L bE ρ q αχ μ hL hρ m j N A)
  refine Integrable.congr (hΦc.continuousOn.integrableOn_compact hsK) ?_
  filter_upwards [hae] with z hz
  exact (berezin_val_towerJointDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
    (μ + m) A _).trans (det_towerBlockedOperator_mul_det_towerCoarseOperator L chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A _ hz).symm

/-- **The weight `|det B| |det 𝒟|` of the second law is integrable on the box**: the modulus of
`integrableOn_det_towerBlockedOperator_mul_det`. -/
theorem integrableOn_norm_det_towerBlockedOperator_mul_norm_det (L : ℕ) [NeZero L]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (hL : 1 < L) (hρ : 0 ≤ ρ) (m : ℝ)
    (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    {z₀ : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ}
    (h0 : (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
      (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z₀ ⟨i, l⟩)).det ≠ 0) :
    IntegrableOn (fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦
      ‖(towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
          (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det‖ *
        ‖(towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
          (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det‖)
      (towerBox (Fin 3) L (κ := κb) (j + 1) N qb)
      (Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N (j + 1) ↦ gaussianReal 0 1) :=
  Integrable.congr (Integrable.norm (integrableOn_det_towerBlockedOperator_mul_det L bE ρ q αχ μ
    hL hρ m j N qb A h0)) (ae_of_all _ fun _ ↦ norm_mul _ _)

/-- **Off the null set, `|det B| |det 𝒟| = Re (det B det 𝒟)`** (QED3_supplement.tex 4c4750b
l.5160–5163: `det B ≥ 0` and `det 𝒟 ≥ 0`): for `L > 1`, at every real mass, depth, radii and
terminal field at which `det B` does not vanish identically in the box coordinates, for almost
every point of the box. -/
theorem ae_norm_det_towerBlockedOperator_mul_norm_det_eq_re (L : ℕ) [NeZero L] {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (hL : 1 < L) (m : ℝ) (k N : ℕ) [NeZero N]
    (qb : Fin k → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    {z₀ : TowerBasisIndex (Fin 3) L κb N k → ℝ}
    (h0 : (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A
      (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z₀ ⟨i, l⟩)).det ≠ 0) :
    ∀ᵐ z ∂(Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N k ↦ gaussianReal 0 1).restrict
        (towerBox (Fin 3) L (κ := κb) k N qb),
      ‖(towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩)).det‖ *
        ‖(towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩)).det‖ =
      ((towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩)).det *
        (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩)).det).re := by
  filter_upwards [ae_isUnit_det_towerBlockedOperator_towerFluctOfBasis L chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ bE k N q αχ m A qb (z₀ := z₀) h0] with z hz
  rw [← norm_mul]
  exact (Complex.re_eq_norm.2 (mul_nonneg
    (det_towerBlockedOperator_chamberGamma_standard_nonneg L ρ k N q αχ m A _)
    (det_towerCoarseOperator_chamberGamma_standard_nonneg L hL ρ k N q αχ m A _ hz))).symm

end Stop

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.div_le_add_three_mul_div_of_chebyshev'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.div_le_add_three_mul_div_of_chebyshev

/-- info:
'AbelianGauge.setIntegral_div_le_add_three_mul_setIntegral_mul_div'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.setIntegral_div_le_add_three_mul_setIntegral_mul_div

/-- info:
'AbelianGauge.nine_sixteenths_mul_norm_det_le_norm_det_of_sum_norm_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.nine_sixteenths_mul_norm_det_le_norm_det_of_sum_norm_sq_le

/-- info:
'AbelianGauge.setIntegral_div_le_add_three_mul_of_coarse_mean'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.setIntegral_div_le_add_three_mul_of_coarse_mean

/-- info:
'AbelianGauge.setIntegral_sdiff_eq_setIntegral_indicator_mul_re'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.setIntegral_sdiff_eq_setIntegral_indicator_mul_re

/-- info:
'AbelianGauge.isUnit_det_and_l2_opNorm_inv_coarseOperatorC_chamberSitePhase_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.isUnit_det_and_l2_opNorm_inv_coarseOperatorC_chamberSitePhase_le

/-- info:
'AbelianGauge.setIntegral_div_le_add_three_mul_of_chamber_mean'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.setIntegral_div_le_add_three_mul_of_chamber_mean

/-- info:
'AbelianGauge.continuous_apply_val'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.continuous_apply_val

/-- info:
'AbelianGauge.integrableOn_det_towerBlockedOperator_mul_det'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.integrableOn_det_towerBlockedOperator_mul_det

/-- info:
'AbelianGauge.integrableOn_norm_det_towerBlockedOperator_mul_norm_det'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.integrableOn_norm_det_towerBlockedOperator_mul_norm_det

/-- info:
'AbelianGauge.ae_norm_det_towerBlockedOperator_mul_norm_det_eq_re'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.ae_norm_det_towerBlockedOperator_mul_norm_det_eq_re
