/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CalibrationConstants

/-!
# The constants of the differentiated tree norms at their printed values

QED3.tex 31a47c5 fixes the constants of prop:interacting-differentiated-norms (l.18519–18549) and
of prop:interacting-tree-log (l.18792–18809) from `L`, `M` and the chamber data (l.21043–21062):
`𝒮 = C^F (24/γ^F)³`, `h_L = 6𝒮`, `C_H = 203 M (C^F)²`, `C_K = 226 𝒮²` (l.17438–17442),
`s_F = (24/γ^F)³`, `C_V^ins = 10³ C_H² s_F⁴ K_pol` (l.18530–18533), `K_pol = 72^{54}/36`
(l.20875), and with `b_- = 1 - L⁻¹`, `μ_- = L⁻³` (l.17305–17306)
`g = (b_-⁻¹ + μ_-⁻¹)^{1/2}`, `h_G = 1 + g`, `θ_CT = μ_- / (12e)`,
`ϑ_0 = min{θ_CT/2, γ^F/8, 1/M}`, `α_G = 2 b_-⁻¹ + 4e μ_-⁻¹ (24/θ_CT)³` (l.17782–17791). The
coarse kernel rows use `C_1 = 226 (C^F)²` (`PolymerInteractionCoarseKernelRows`). The proof of
prop:interacting-differentiated-norms uses `C_K ≤ C_H s_F²` and `C_H ≥ 2` (l.18692–18694). This
file proves the closed conditions that the frame of the reference roots asks of these constants,
at their printed values, from `L > 1`, `M = L^m` with `m ≥ 1`, `C^F ≥ 1` and `0 < γ^F ≤ 1`
(the calibrated constants of l.17382–17384: `C^F ≥ 608 e a'` with `a' ≥ 1`).

* `treeConstants_conditions`: the closed conditions at the printed values.
* `treeConstants_conditions_witness`: the hypotheses at the calibrated `C^F` and `γ^F = 1`.

## References

* QED3.tex 31a47c5: l.17305–17306, l.17382–17384, l.17438–17442, l.17782–17791,
  l.18530–18533, l.18692–18694, l.20875, l.21043–21062.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- **The closed conditions on the constants of the differentiated tree norms, at their printed
values** (QED3.tex 31a47c5 l.17438–17442, l.17782–17791, l.18530–18533, l.18692–18694,
l.21043–21062): for `L > 1`, `m ≥ 1` (`M = L^m`), `C^F ≥ 1` and `0 < γ^F ≤ 1`, with
`𝒮 = responseScaleConst C^F γ^F`, `h_L = 6𝒮`, `C_H = legDerivConst M C^F`, `C_K = 226 𝒮²`,
`C_1 = 226 (C^F)²`, `s_F = (24/γ^F)³`, `b_- = 1 - L⁻¹`, `μ_- = L⁻³`,
`h_G = 1 + (b_-⁻¹ + μ_-⁻¹)^{1/2}`, `θ_CT = μ_- / (12e)`, `ϑ_0 = min{θ_CT/2, γ^F/8, 1/M}` and
`α_G = 2 b_-⁻¹ + 4e μ_-⁻¹ (24/θ_CT)³`: `0 ≤ α_G`, `0 < ϑ_0`, `0 ≤ C_V^ins` (`insertionConst`),
`ϑ_0 M ≤ 2`, `1 ≤ h_L`, `1 ≤ h_G`, `1 ≤ K_pol`, `ϑ_0 ≤ γ^F/8`, `ϑ_0 M ≤ 1`, `0 ≤ C_K`,
`C_K ≤ C_H s_F²`, `2 ≤ C_H`, `0 ≤ C_1` and `C_1 s_F² ≤ C_K`. These are the premises `hαG`,
`hϑ₀` (with `ϑ_0 > 0`), `hCV`, `hϑL`, `B_hhL`, `B_hhG`, `B_hKpol`, `B_hϑγ`, `B_hϑM`, `B_hCK0`,
`B_hCK`, `B_hCH`, `B_hC₁`, `B_hCK₁` of the frame of the reference roots
(`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`) at `K_V = K_pol`. -/
theorem treeConstants_conditions {L : ℕ} (hL : 1 < L) {m : ℕ} (hm : 1 ≤ m) {CF γF : ℝ}
    (hCF : 1 ≤ CF) (hγ0 : 0 < γF) (hγ1 : γF ≤ 1) :
    let M : ℝ := ((L ^ m : ℕ) : ℝ)
    let sF : ℝ := (24 / γF) ^ 3
    let hLc : ℝ := 6 * responseScaleConst CF γF
    let CH : ℝ := legDerivConst M CF
    let CK : ℝ := 226 * responseScaleConst CF γF ^ 2
    let C₁ : ℝ := 226 * CF ^ 2
    let bm : ℝ := 1 - (L : ℝ)⁻¹
    let μm : ℝ := (L : ℝ)⁻¹ ^ 3
    let hG : ℝ := 1 + √(bm⁻¹ + μm⁻¹)
    let θCT : ℝ := μm / (12 * Real.exp 1)
    let ϑ₀ : ℝ := min (θCT / 2) (min (γF / 8) (1 / M))
    let αG : ℝ := 2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / θCT) ^ 3
    0 ≤ αG ∧ 0 < ϑ₀ ∧ 0 ≤ insertionConst CH γF ∧ ϑ₀ * M ≤ 2 ∧ 1 ≤ hLc ∧ 1 ≤ hG ∧
      1 ≤ Polymer.count₀ ∧ ϑ₀ ≤ γF / 8 ∧ ϑ₀ * M ≤ 1 ∧ 0 ≤ CK ∧ CK ≤ CH * sF ^ 2 ∧ 2 ≤ CH ∧
      0 ≤ C₁ ∧ C₁ * sF ^ 2 ≤ CK := by
  intro M sF hLc CH CK C₁ bm μm hG θCT ϑ₀ αG
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := one_pos.trans hL1
  have hM2 : (2 : ℝ) ≤ M := by
    have h2 : 2 ≤ L ^ m :=
      (show 2 ≤ L by omega).trans (le_self_pow₀ (by omega : 1 ≤ L) (by omega : m ≠ 0))
    change (2 : ℝ) ≤ ((L ^ m : ℕ) : ℝ)
    exact_mod_cast h2
  have hM0 : (0 : ℝ) < M := by linarith
  have hbm : 0 < bm := by
    have : (L : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL1
    change 0 < 1 - (L : ℝ)⁻¹
    linarith
  have hμm : 0 < μm := pow_pos (inv_pos.2 hL0) 3
  have hθ : 0 < θCT := div_pos hμm (by positivity)
  have hsF : 1 ≤ sF := one_le_pow₀ ((one_le_div hγ0).2 (by linarith))
  have h𝒮 : 1 ≤ responseScaleConst CF γF := one_le_mul_of_one_le_of_one_le hCF hsF
  have hϑγ : ϑ₀ ≤ γF / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hϑM' : ϑ₀ ≤ 1 / M := (min_le_right _ _).trans (min_le_right _ _)
  have hϑM : ϑ₀ * M ≤ 1 := (le_div_iff₀ hM0).1 hϑM'
  have hK : (1 : ℝ) ≤ Polymer.count₀ := by
    rw [Polymer.count₀_eq]
    norm_num
  have hCF2 : 1 ≤ CF ^ 2 := one_le_pow₀ hCF
  refine ⟨?_, ?_, ?_, by linarith, ?_, ?_, hK, hϑγ, hϑM, ?_, ?_, ?_, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (by norm_num) (inv_pos.2 hbm).le)
      (mul_nonneg (mul_nonneg (by positivity) (inv_pos.2 hμm).le)
        (pow_nonneg (div_pos (by norm_num) hθ).le 3))
  · exact lt_min (half_pos hθ) (lt_min (div_pos hγ0 (by norm_num)) (div_pos one_pos hM0))
  · rw [insertionConst]
    exact mul_nonneg (by positivity) (zero_le_one.trans hK)
  · change 1 ≤ 6 * responseScaleConst CF γF
    linarith
  · change 1 ≤ 1 + √(bm⁻¹ + μm⁻¹)
    linarith [Real.sqrt_nonneg (bm⁻¹ + μm⁻¹)]
  · change 0 ≤ 226 * responseScaleConst CF γF ^ 2
    positivity
  · change 226 * (CF * sF) ^ 2 ≤ 203 * M * CF ^ 2 * sF ^ 2
    have hX : 0 ≤ CF ^ 2 * sF ^ 2 := by positivity
    rw [show (CF * sF) ^ 2 = CF ^ 2 * sF ^ 2 by ring]
    nlinarith [mul_le_mul_of_nonneg_right hM2 hX]
  · change 2 ≤ 203 * M * CF ^ 2
    nlinarith
  · change 0 ≤ 226 * CF ^ 2
    positivity
  · change 226 * CF ^ 2 * sF ^ 2 ≤ 226 * (CF * sF) ^ 2
    exact le_of_eq (by ring)

/-- **Witness of `treeConstants_conditions`** (QED3.tex 31a47c5 l.17382–17384, l.21043–21047):
for every `L > 1`, `m ≥ 1`, `a'` and `κ'`, its hypotheses hold at the calibrated fermion constant
`C^F = fermionCalibConst L a' κ' L^m` (`≥ 4`) and `γ^F = 1`, and there `ϑ_0 > 0` and
`C_K ≤ C_H s_F²`. SAID FIRST: `γ^F = 1` is one admissible value, not the chamber's `γ^F`. -/
theorem treeConstants_conditions_witness {L : ℕ} (hL : 1 < L) {m : ℕ} (hm : 1 ≤ m) (a' κ' : ℝ) :
    1 ≤ fermionCalibConst L a' κ' ((L ^ m : ℕ) : ℝ) ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
      0 < min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (1 / 8) (1 / ((L ^ m : ℕ) : ℝ))) ∧
      226 * responseScaleConst (fermionCalibConst L a' κ' ((L ^ m : ℕ) : ℝ)) 1 ^ 2 ≤
        legDerivConst ((L ^ m : ℕ) : ℝ) (fermionCalibConst L a' κ' ((L ^ m : ℕ) : ℝ)) *
          ((24 / 1) ^ 3) ^ 2 := by
  have hCF : 1 ≤ fermionCalibConst L a' κ' ((L ^ m : ℕ) : ℝ) := by
    linarith [four_le_fermionCalibConst L a' κ' ((L ^ m : ℕ) : ℝ)]
  have H := treeConstants_conditions hL hm hCF one_pos le_rfl
  dsimp only at H
  obtain ⟨-, hϑ, -, -, -, -, -, -, -, -, hCK, -⟩ := H
  exact ⟨hCF, one_pos, le_rfl, hϑ, hCK⟩

end AbelianGauge

/-- info:
'AbelianGauge.treeConstants_conditions'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.treeConstants_conditions

/-- info:
'AbelianGauge.treeConstants_conditions_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.treeConstants_conditions_witness
