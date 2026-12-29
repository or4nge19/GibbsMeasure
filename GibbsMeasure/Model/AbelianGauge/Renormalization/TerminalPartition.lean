/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainder
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The partition bound of the terminal measure as a reduction

QED3.tex 31a47c5 prop:term-partition-bounds (l.15016–15038, proof l.15040–15095): for a controlled
real pair on `R ∈ {R*, L R*}`,
* eq:term-small-field-mass (l.15019–15025):
  `e^{-ε_k^v ℓ_*³} R^tw_θ (1 - ε₁)(1 - ε₄) ≤ ν^θ(𝔊) ≤ e^{-ε_k^v ℓ_*³} R^tw_θ (1 + ε₁)`;
* eq:term-full-mass (l.15026–15028): `(1 - ε₃) ν̄(1) ≤ ν̄(𝔊) ≤ ν̄(1)`;
* eq:term-partition-free-bound (l.15031–15037):
  `|log z_{r,n} - log z^free_{r,n} - ε_in^v n³ + ε_k^v ℓ_*³| ≤ 2ε₁ + ε₂ + 2ε₃ + 2ε₄`
  `≤ 2e_*^{1/4-9ε}`.

This file proves the two steps of the print's proof at abstract data, as **REDUCTIONS, NOT the
source statement**:
* `ofReal_mul_integral_mul_one_add_re_bounds`: the step of eq:term-small-field-mass
  (l.15040–15054): if the small-field mass is `P ∫ χ (1 + r) dm_*` with a real prefactor
  `P ≥ 0` (eq:term-Borel-observable at `Φ = 1` with eq:term-density-remainder), `|r| ≤ ε₁` and
  `1 - ε₄ ≤ m_*(χ) ≤ 1`, then its real part lies between `P (1 - ε₁)(1 - ε₄)` and `P (1 + ε₁)`.
  No reality premise: the print's "the last integral equals its real part" (l.15048–15050) is
  replaced by taking real parts, which is all that the logarithms below use.
* `abs_log_partition_sub_le_of_massBounds`: the scalar part of the logarithms (l.15060–15091).
* `abs_log_partition_sub_le_of_twistAverage`: the REDUCTION of the first inequality of
  eq:term-partition-free-bound on eq:term-small-field-mass at every twist `θ`, eq:term-full-mass,
  eq:term-penalty-twist-bound (l.14737–14742, in the printed logarithmic form, with the positivity
  of both ratios, l.14743), eq:term-matter-normalization (l.15007–15010) and the twist averages
  `ν̄(𝔊) = ∫ ν^θ(𝔊)`, `z^free = ∫ det(D^ch[qH_θ] + m̄η)` (l.14551–14556) for a probability measure
  of the twists. The errors `ε₁, ε₃, ε₄` lie in `[0, 1/2]` (l.15086); `ε₂` is any real.
The second inequality (`≤ 2e_*^{1/4-9ε}`, l.15091–15095) needs the terminal values of the errors
and is not stated here. The carrier instances (`ν^θ` the fine-weight measure of
`setIntegral_towerGood_fineWeight_eq`, `z = matterPartition`, `z^free`) are owed.

## References

* QED3.tex 31a47c5 §subsec:term-partition-bounds l.15000–15095.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace AbelianGauge

/-- **The small-field mass from the remainder representation, real part** (the step of QED3.tex
31a47c5 eq:term-small-field-mass, l.15040–15054, at abstract data; REDUCTION): for a cutoff
`0 ≤ χ` of mass between `1 - ε₄` and `1`, a complex remainder `‖r‖ ≤ ε ≤ 1` and a real
prefactor `P ≥ 0`, the real part of `P ∫ χ (1 + r)` lies between `P (1 - ε)(1 - ε₄)` and
`P (1 + ε)`. -/
theorem ofReal_mul_integral_mul_one_add_re_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (χ : Ω → ℝ) (r : Ω → ℂ) {P ε ε₄ : ℝ} (hP : 0 ≤ P)
    (hχ0 : ∀ᵐ x ∂μ, 0 ≤ χ x) (hχ : Integrable χ μ)
    (hr : Integrable (fun x ↦ (χ x : ℂ) * r x) μ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε : ∀ᵐ x ∂μ, ‖r x‖ ≤ ε) (hlower : 1 - ε₄ ≤ ∫ x, χ x ∂μ)
    (hupper : ∫ x, χ x ∂μ ≤ 1) :
    P * ((1 - ε) * (1 - ε₄)) ≤ ((P : ℂ) * ∫ x, (χ x : ℂ) * (1 + r x) ∂μ).re ∧
      ((P : ℂ) * ∫ x, (χ x : ℂ) * (1 + r x) ∂μ).re ≤ P * (1 + ε) := by
  have hint : Integrable (fun x ↦ (χ x : ℂ) * (1 + r x)) μ := by
    have h : (fun x ↦ (χ x : ℂ) * (1 + r x)) = fun x ↦ (χ x : ℂ) + (χ x : ℂ) * r x :=
      funext fun x ↦ by ring
    rw [h]
    exact hχ.ofReal.add hr
  have hre : (∫ x, (χ x : ℂ) * (1 + r x) ∂μ).re =
      terminalSmallFieldMass μ χ (fun x ↦ (r x).re) := by
    rw [terminalSmallFieldMass, ← RCLike.re_to_complex, ← integral_re hint]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp
  have hr' : Integrable (fun x ↦ χ x * (r x).re) μ :=
    hr.re.congr (ae_of_all _ fun x ↦ by simp)
  have hε' : ∀ᵐ x ∂μ, |(r x).re| ≤ ε := hε.mono fun x hx ↦ (Complex.abs_re_le_norm _).trans hx
  obtain ⟨h1, h2⟩ := terminalSmallFieldMass_bounds μ χ (fun x ↦ (r x).re) hχ0 hχ hr' hε0 hε1 hε'
    hlower hupper
  rw [Complex.re_ofReal_mul, hre]
  exact ⟨mul_le_mul_of_nonneg_left h1 hP, mul_le_mul_of_nonneg_left h2 hP⟩

/-- `-2x ≤ log (1 - x)` for `0 ≤ x ≤ 1/2` (the inequality `-log (1 - x) ≤ 2x` of QED3.tex
31a47c5 l.15087–15089). -/
theorem neg_two_mul_le_log_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    -(2 * x) ≤ Real.log (1 - x) := by
  have h1 : 0 < 1 - x := by linarith
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 h1)
  rw [Real.log_inv] at h2
  have h3 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [inv_eq_one_div, div_sub_one h1.ne', div_le_iff₀ h1]
    nlinarith
  linarith

/-- **The logarithms of the partition bound, scalar part** (QED3.tex 31a47c5, proof of
eq:term-partition-free-bound l.15060–15091): from the averaged small-field mass
`e^{-V_k} I (1 - ε₁)(1 - ε₄) ≤ ν̄(𝔊) ≤ e^{-V_k} I (1 + ε₁)` (`I` the average of `R^tw_θ`), the
averaged twist comparison `e^{-ε₂} z^free ≤ D₀ I ≤ e^{ε₂} z^free`, the full mass
`(1 - ε₃) ν̄(1) ≤ ν̄(𝔊) ≤ ν̄(1)` and the normalisation `z = e^{V_in} D₀ ν̄(1)`:
`|log z - log z^free - V_in + V_k| ≤ 2ε₁ + ε₂ + 2ε₃ + 2ε₄` (`V_in = ε_in^v n³`,
`V_k = ε_k^v ℓ_*³`). -/
theorem abs_log_partition_sub_le_of_massBounds {z zfree Vin Vk D0 ν1 νG I ε₁ ε₂ ε₃ ε₄ : ℝ}
    (hD0 : 0 < D0) (hzf : 0 < zfree) (hε₁ : 0 ≤ ε₁) (hε₁' : ε₁ ≤ 1 / 2) (hε₃ : 0 ≤ ε₃)
    (hε₃' : ε₃ ≤ 1 / 2) (hε₄ : 0 ≤ ε₄) (hε₄' : ε₄ ≤ 1 / 2)
    (hGl : Real.exp (-Vk) * I * (1 - ε₁) * (1 - ε₄) ≤ νG)
    (hGu : νG ≤ Real.exp (-Vk) * I * (1 + ε₁))
    (hTl : Real.exp (-ε₂) * zfree ≤ D0 * I) (hTu : D0 * I ≤ Real.exp ε₂ * zfree)
    (hFl : (1 - ε₃) * ν1 ≤ νG) (hFu : νG ≤ ν1) (hz : z = Real.exp Vin * D0 * ν1) :
    |Real.log z - Real.log zfree - Vin + Vk| ≤ 2 * ε₁ + ε₂ + 2 * ε₃ + 2 * ε₄ := by
  have h1 : 0 < 1 - ε₁ := by linarith
  have h4 : 0 < 1 - ε₄ := by linarith
  have h3 : 0 < 1 - ε₃ := by linarith
  have h1' : 0 < 1 + ε₁ := by linarith
  have hc : 0 < (1 - ε₁) * (1 - ε₄) := mul_pos h1 h4
  have hA : 0 < Real.exp (-Vk) * ((1 - ε₁) * (1 - ε₄)) := mul_pos (Real.exp_pos _) hc
  have hB : 0 < Real.exp (-Vk) * ((1 - ε₁) * (1 - ε₄)) * Real.exp (-ε₂) :=
    mul_pos hA (Real.exp_pos _)
  have hLpos : 0 < Real.exp (-Vk) * ((1 - ε₁) * (1 - ε₄)) * Real.exp (-ε₂) * zfree :=
    mul_pos hB hzf
  have hL : Real.exp (-Vk) * ((1 - ε₁) * (1 - ε₄)) * Real.exp (-ε₂) * zfree ≤ D0 * ν1 :=
    calc Real.exp (-Vk) * ((1 - ε₁) * (1 - ε₄)) * Real.exp (-ε₂) * zfree
        = Real.exp (-Vk) * ((1 - ε₁) * (1 - ε₄)) * (Real.exp (-ε₂) * zfree) := by ring
      _ ≤ Real.exp (-Vk) * ((1 - ε₁) * (1 - ε₄)) * (D0 * I) :=
        mul_le_mul_of_nonneg_left hTl hA.le
      _ = D0 * (Real.exp (-Vk) * I * (1 - ε₁) * (1 - ε₄)) := by ring
      _ ≤ D0 * νG := mul_le_mul_of_nonneg_left hGl hD0.le
      _ ≤ D0 * ν1 := mul_le_mul_of_nonneg_left hFu hD0.le
  have hX : 0 < D0 * ν1 := hLpos.trans_le hL
  have hA' : 0 < Real.exp (-Vk) * (1 + ε₁) := mul_pos (Real.exp_pos _) h1'
  have hB' : 0 < Real.exp (-Vk) * (1 + ε₁) * Real.exp ε₂ := mul_pos hA' (Real.exp_pos _)
  have hU : (1 - ε₃) * (D0 * ν1) ≤ Real.exp (-Vk) * (1 + ε₁) * Real.exp ε₂ * zfree :=
    calc (1 - ε₃) * (D0 * ν1) = D0 * ((1 - ε₃) * ν1) := by ring
      _ ≤ D0 * νG := mul_le_mul_of_nonneg_left hFl hD0.le
      _ ≤ D0 * (Real.exp (-Vk) * I * (1 + ε₁)) := mul_le_mul_of_nonneg_left hGu hD0.le
      _ = Real.exp (-Vk) * (1 + ε₁) * (D0 * I) := by ring
      _ ≤ Real.exp (-Vk) * (1 + ε₁) * (Real.exp ε₂ * zfree) :=
        mul_le_mul_of_nonneg_left hTu hA'.le
      _ = Real.exp (-Vk) * (1 + ε₁) * Real.exp ε₂ * zfree := by ring
  have eL : Real.log (Real.exp (-Vk) * ((1 - ε₁) * (1 - ε₄)) * Real.exp (-ε₂) * zfree) =
      -Vk + (Real.log (1 - ε₁) + Real.log (1 - ε₄)) + -ε₂ + Real.log zfree := by
    rw [Real.log_mul hB.ne' hzf.ne', Real.log_mul hA.ne' (Real.exp_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' hc.ne', Real.log_mul h1.ne' h4.ne', Real.log_exp,
      Real.log_exp]
  have eU : Real.log (Real.exp (-Vk) * (1 + ε₁) * Real.exp ε₂ * zfree) =
      -Vk + Real.log (1 + ε₁) + ε₂ + Real.log zfree := by
    rw [Real.log_mul hB'.ne' hzf.ne', Real.log_mul hA'.ne' (Real.exp_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' h1'.ne', Real.log_exp, Real.log_exp]
  have eU' : Real.log ((1 - ε₃) * (D0 * ν1)) = Real.log (1 - ε₃) + Real.log (D0 * ν1) :=
    Real.log_mul h3.ne' hX.ne'
  have ez : Real.log z = Vin + Real.log (D0 * ν1) := by
    rw [hz, mul_assoc, Real.log_mul (Real.exp_pos _).ne' hX.ne', Real.log_exp]
  have hlogL := Real.log_le_log hLpos hL
  rw [eL] at hlogL
  have hlogU := Real.log_le_log (mul_pos h3 hX) hU
  rw [eU', eU] at hlogU
  have l1 := neg_two_mul_le_log_one_sub hε₁ hε₁'
  have l3 := neg_two_mul_le_log_one_sub hε₃ hε₃'
  have l4 := neg_two_mul_le_log_one_sub hε₄ hε₄'
  have u1 : Real.log (1 + ε₁) ≤ 1 + ε₁ - 1 := Real.log_le_sub_one_of_pos h1'
  rw [ez, abs_le]
  constructor <;> linarith

/-- **The twist comparison in the printed logarithmic form gives the multiplicative form**
(QED3.tex 31a47c5 eq:term-penalty-twist-bound l.14737–14742, with both ratios positive,
l.14743): `|log R - log (D_θ / D₀)| ≤ ε` gives `e^{-ε} D_θ ≤ D₀ R ≤ e^{ε} D_θ`. -/
theorem exp_neg_mul_le_mul_of_abs_log_sub_log_div_le {R Dθ D0 ε : ℝ} (hR : 0 < R)
    (hDθ : 0 < Dθ) (hD0 : 0 < D0) (h : |Real.log R - Real.log (Dθ / D0)| ≤ ε) :
    Real.exp (-ε) * Dθ ≤ D0 * R ∧ D0 * R ≤ Real.exp ε * Dθ := by
  have hq : 0 < Dθ / D0 := div_pos hDθ hD0
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hu : R ≤ Real.exp ε * (Dθ / D0) :=
    calc R = Real.exp (Real.log R) := (Real.exp_log hR).symm
      _ ≤ Real.exp (ε + Real.log (Dθ / D0)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp ε * (Dθ / D0) := by rw [Real.exp_add, Real.exp_log hq]
  have hl : Real.exp (-ε) * (Dθ / D0) ≤ R :=
    calc Real.exp (-ε) * (Dθ / D0) = Real.exp (-ε + Real.log (Dθ / D0)) := by
          rw [Real.exp_add, Real.exp_log hq]
      _ ≤ Real.exp (Real.log R) := Real.exp_le_exp.2 (by linarith)
      _ = R := Real.exp_log hR
  have hD0' : D0 ≠ 0 := hD0.ne'
  constructor
  · calc Real.exp (-ε) * Dθ = D0 * (Real.exp (-ε) * (Dθ / D0)) := by field_simp
      _ ≤ D0 * R := mul_le_mul_of_nonneg_left hl hD0.le
  · calc D0 * R ≤ D0 * (Real.exp ε * (Dθ / D0)) := mul_le_mul_of_nonneg_left hu hD0.le
      _ = Real.exp ε * Dθ := by field_simp

/-- **REDUCTION of QED3.tex 31a47c5 prop:term-partition-bounds, eq:term-partition-free-bound
(its first inequality, l.15031–15037; proof l.15060–15091), NOT the source statement**: on
eq:term-small-field-mass at every twist `θ` (`G θ` the small-field mass `ν^θ(𝔊)`, or its real
part), eq:term-full-mass, eq:term-penalty-twist-bound in the printed logarithmic form
(`Dθ θ = det(D^ch[qH_θ] + m̄η)`, `D₀ = det(D^ch[0] + m̄η)`, `R θ = R^tw_θ`, all positive),
eq:term-matter-normalization `z = e^{V_in} D₀ ν̄(1)` and the twist averages `ν̄(𝔊) = ∫ G`,
`z^free = ∫ Dθ` over a probability measure of the twists, with `ε₁, ε₃, ε₄ ∈ [0, 1/2]`:
`|log z - log z^free - V_in + V_k| ≤ 2ε₁ + ε₂ + 2ε₃ + 2ε₄`. The instances (the fine-weight
measure `ν^θ`, `z = matterPartition`, `z^free`, the errors at the stop) are owed. -/
theorem abs_log_partition_sub_le_of_twistAverage {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] {G R Dθ : Θ → ℝ}
    {z zfree Vin Vk D0 ν1 νG ε₁ ε₂ ε₃ ε₄ : ℝ}
    (hG : Integrable G μ) (hRi : Integrable R μ) (hDi : Integrable Dθ μ)
    (hR : ∀ θ, 0 < R θ) (hD : ∀ θ, 0 < Dθ θ) (hD0 : 0 < D0)
    (hε₁ : 0 ≤ ε₁) (hε₁' : ε₁ ≤ 1 / 2) (hε₃ : 0 ≤ ε₃) (hε₃' : ε₃ ≤ 1 / 2) (hε₄ : 0 ≤ ε₄)
    (hε₄' : ε₄ ≤ 1 / 2)
    (hsmall : ∀ θ, Real.exp (-Vk) * R θ * (1 - ε₁) * (1 - ε₄) ≤ G θ ∧
      G θ ≤ Real.exp (-Vk) * R θ * (1 + ε₁))
    (htwist : ∀ θ, |Real.log (R θ) - Real.log (Dθ θ / D0)| ≤ ε₂)
    (hνG : νG = ∫ θ, G θ ∂μ) (hFl : (1 - ε₃) * ν1 ≤ νG) (hFu : νG ≤ ν1)
    (hz : z = Real.exp Vin * D0 * ν1) (hzfree : zfree = ∫ θ, Dθ θ ∂μ) :
    |Real.log z - Real.log zfree - Vin + Vk| ≤ 2 * ε₁ + ε₂ + 2 * ε₃ + 2 * ε₄ := by
  have htw : ∀ θ, Real.exp (-ε₂) * Dθ θ ≤ D0 * R θ ∧ D0 * R θ ≤ Real.exp ε₂ * Dθ θ :=
    fun θ ↦ exp_neg_mul_le_mul_of_abs_log_sub_log_div_le (hR θ) (hD θ) hD0 (htwist θ)
  have hzf : 0 < zfree := by
    rw [hzfree]
    refine (integral_pos_iff_support_of_nonneg (fun θ ↦ (hD θ).le) hDi).2 ?_
    have hs : Function.support Dθ = Set.univ := Set.eq_univ_of_forall fun θ ↦ (hD θ).ne'
    rw [hs, measure_univ]
    exact one_pos
  refine abs_log_partition_sub_le_of_massBounds (I := ∫ θ, R θ ∂μ) hD0 hzf hε₁ hε₁' hε₃ hε₃'
    hε₄ hε₄' ?_ ?_ ?_ ?_ hFl hFu hz
  · rw [hνG]
    calc Real.exp (-Vk) * (∫ θ, R θ ∂μ) * (1 - ε₁) * (1 - ε₄)
        = ∫ θ, Real.exp (-Vk) * R θ * (1 - ε₁) * (1 - ε₄) ∂μ := by
          rw [integral_mul_const, integral_mul_const, integral_const_mul]
      _ ≤ ∫ θ, G θ ∂μ := integral_mono (((hRi.const_mul _).mul_const _).mul_const _) hG
          fun θ ↦ (hsmall θ).1
  · rw [hνG]
    calc ∫ θ, G θ ∂μ ≤ ∫ θ, Real.exp (-Vk) * R θ * (1 + ε₁) ∂μ :=
          integral_mono hG ((hRi.const_mul _).mul_const _) fun θ ↦ (hsmall θ).2
      _ = Real.exp (-Vk) * (∫ θ, R θ ∂μ) * (1 + ε₁) := by
          rw [integral_mul_const, integral_const_mul]
  · rw [hzfree, ← integral_const_mul, ← integral_const_mul]
    exact integral_mono (hDi.const_mul _) (hRi.const_mul _) fun θ ↦ (htw θ).1
  · rw [hzfree, ← integral_const_mul, ← integral_const_mul]
    exact integral_mono (hRi.const_mul _) (hDi.const_mul _) fun θ ↦ (htw θ).2

/-- **Witness of `abs_log_partition_sub_le_of_twistAverage`**: its premises hold at one twist
with unit masses and determinants, `ε₁ = ε₃ = ε₄ = 0`, any `ε₂ ≥ 0`, any `V_in`. -/
theorem abs_log_partition_sub_le_of_twistAverage_unit (Vin ε₂ : ℝ) (hε₂ : 0 ≤ ε₂) :
    |Real.log (Real.exp Vin * 1 * 1) - Real.log 1 - Vin + 0| ≤
      2 * 0 + ε₂ + 2 * 0 + 2 * 0 := by
  refine abs_log_partition_sub_le_of_twistAverage (Measure.dirac ()) (G := fun _ ↦ 1)
    (R := fun _ ↦ 1) (Dθ := fun _ ↦ 1) (ν1 := 1) (νG := 1) (integrable_const _)
    (integrable_const _) (integrable_const _) (fun _ ↦ one_pos) (fun _ ↦ one_pos) one_pos
    le_rfl (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num) (fun _ ↦ ⟨by simp, by simp⟩)
    (fun _ ↦ by simpa using hε₂) (by simp) (by simp) le_rfl rfl (by simp)

end AbelianGauge
